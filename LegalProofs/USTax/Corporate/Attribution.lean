import LegalProofs.USTax.Corporate.Investment

namespace Legal.USTax.Corporate

/-- A direction of attribution of a particular block. Entity interest is in value, or the
applicable actuarial/partnership proportion. Family and option edges identify the qualifying
relative or the precise optioned block. Remote trust interests are excluded by the caller. -/
inductive AttributionEdge where
  | family
  | option (lot : Nat)
  | fromPartnership (shareBp : Nat)
  | fromCorporation (shareBp : Nat)
  | toPartnership
  | toCorporation (shareBp : Nat)
  | fromTrust (shareBp : Nat)
  | toTrust
  deriving Repr, BEq

structure Relation where
  source : Nat
  recipient : Nat
  rule : AttributionEdge
  deriving Repr

private def isDown : AttributionEdge → Bool
  | .fromPartnership _ | .fromCorporation _ | .fromTrust _ => true
  | _ => false

private def isUp : AttributionEdge → Bool
  | .toPartnership | .toCorporation _ | .toTrust => true
  | _ => false

private def reach (edges : List Relation) (lot target owner amount : Nat)
    (previous : Option AttributionEdge) (seen : List Nat) (fuel : Nat) : Except String Nat := do
  if owner == target then return amount
  match fuel with
  | 0 => return 0
  | n+1 =>
    let mut outcomes := []
    for e in edges do
      if e.source != owner || seen.contains e.recipient then continue
      if previous == some .family && e.rule == .family then continue
      if previous.any isUp && isDown e.rule then continue
      let rate := match e.rule with
        | .option id => if id == lot then 10000 else 0
        | .fromPartnership p | .fromTrust p => p
        | .fromCorporation p => if p ≥ 5000 then p else 0
        | .toCorporation p => if p ≥ 5000 then 10000 else 0
        | _ => 10000
      if rate == 0 then continue
      if rate > 10000 || amount * rate % 10000 != 0 then throw "invalid or inexact attributable proportion"
      let got ← reach edges lot target e.recipient (amount * rate / 10000) (some e.rule)
        (e.recipient :: seen) n
      if got > 0 then outcomes := got :: outcomes
    if outcomes.contains amount then return amount
    match outcomes with
    | [] => return 0
    | [only] => return only
    | _ => throw "overlapping fractional attribution paths require disjoint block allocations"

/-- Ordinary §318(a) (without a special statutory threshold substitution), one target issuer.
Each input pair contains a unique lot id and its directly owned holding. Options must refer to
unsplit blocks. Reattribution carries its provenance to enforce (a)(5)(B) and (C). -/
def constructiveShares (lots : List (Nat × Holding)) (edges : List Relation) (target : Nat) :
    Except String (List Holding) := do
  if !(lots.map Prod.fst).Nodup then throw "duplicate ownership block"
  lots.mapM fun (lot,h) => do
    let n ← reach edges lot target h.owner h.shares none [h.owner] edges.length
    return {h with owner := target, shares := n}

end Legal.USTax.Corporate
