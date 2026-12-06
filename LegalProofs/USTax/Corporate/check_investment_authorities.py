"""Find candidate regulations for §351(e) in GovInfo annual XML and dated eCFR XML."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import xml.etree.ElementTree as ET
from zipfile import is_zipfile, ZipFile


# Use both direct references and text of possible delegations. These are discovery
# queries. A reference to §351(e) in an unrelated example does not exercise it.
CITATION = re.compile(r"(?<![\d.])351\s*\(e\)", re.I)
DELEGATION = re.compile(r"(?<![\d.])351\s*\(e\)\s*\(1\)\s*\(B\)\s*\((?:vii|viii)\)", re.I)
REGULATION = re.compile(r"\b1\.351-1\s*\(c\)", re.I)
COMPANY = re.compile(r"investment compan(?:y|ies)", re.I)
SECTION_351 = re.compile(r"(?<!\d)351(?!\d)")
TERMS = re.compile(r"specified in regulations|to the extent provided in regulations|"
                   r"not treated as stock and securities|ratable share of the assets of such entit", re.I)
SECURITIES = re.compile(r"stocks? and securities", re.I)
SEARCH_NAMES = ("delegated clause", "section 351(e)", "regulation 1.351-1(c)",
                "351 and investment company", "delegation wording")


def normalized(node):
    return " ".join("".join(node.itertext()).split()).replace("–", "-").replace("‑", "-")


def annual_sections(archive):
    expected = {f"CFR-2025-title26-vol{v}.xml" for v in range(1, 23)}
    if set(archive.namelist()) != expected:
        raise ValueError("expected all 22 XML volumes in the 2025 Title 26 download")
    for volume in range(1, 23):
        doc = ET.fromstring(archive.read(f"CFR-2025-title26-vol{volume}.xml"))
        revised = doc.findtext("FMTR/TITLEPG/REVISED", "")
        if revised != "Revised as of April 1, 2025":
            print(f"Volume {volume} front matter reads {revised!r}")
        for section in doc.iter("SECTION"):
            number = section.find("SECTNO")
            if number is not None:
                yield normalized(number), section


def ecfr_sections(path):
    doc = ET.parse(path)
    title = doc.find("./DIV1")
    if title is None or title.get("TYPE") != "TITLE" or title.get("N") != "26":
        raise ValueError("expected a complete eCFR Title 26 XML file")
    for element in title.iter():
        if element.get("TYPE") == "SECTION":
            yield "§ " + element.attrib["N"], element


def screen(sections, show_passages):
    hits = {name: Counter() for name in SEARCH_NAMES}
    count = 0
    direct_in_full_text = set()
    for label, section in sections:
        count += 1
        if DELEGATION.search(normalized(section)):
            direct_in_full_text.add(label)
        for node in section.iter():
            if node.tag not in {"P", "FP", "PSPACE"}:
                continue
            paragraph = normalized(node)
            company = bool(COMPANY.search(paragraph))
            matches = (DELEGATION.search(paragraph), CITATION.search(paragraph),
                       REGULATION.search(paragraph), company and SECTION_351.search(paragraph),
                       (company or SECURITIES.search(paragraph)) and TERMS.search(paragraph))
            for name, matched in zip(SEARCH_NAMES, matches):
                if matched:
                    hits[name][label] += 1
                    if show_passages:
                        print(name, label, paragraph, sep="\t")
    print(f"{count} section elements screened")
    print("Delegated-clause references anywhere in section text:", sorted(direct_in_full_text))
    for name, sections_hit in hits.items():
        details = ", ".join(f"{s} ({n})" for s, n in sorted(sections_hit.items()))
        print(f"{name}: {sum(sections_hit.values())} paragraph matches; {details}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--show-passages", action="store_true")
    args = parser.parse_args()
    for path in args.files:
        digest = hashlib.sha256()
        with path.open("rb") as source:
            for block in iter(lambda: source.read(1024 * 1024), b""):
                digest.update(block)
        print(path.name, digest.hexdigest())
        if is_zipfile(path):
            with ZipFile(path) as archive:
                screen(annual_sections(archive), args.show_passages)
        else:
            screen(ecfr_sections(path), args.show_passages)


if __name__ == "__main__":
    main()
