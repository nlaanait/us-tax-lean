import LegalProofs.USTax.Hunt.Partnership
namespace Legal.USTax.Hunt.Partnership

private def founders (secondIssuer : Nat) : State :=
  { start1 with
    persons := #[person0 0, person0 0]
    assets := #[{asset0 0 .security 100 40 0 with securityIssue := some (1, 0)},
                {asset0 1 .security 100 40 1 with securityIssue := some (secondIssuer, 0)}] }

private def gains (s : Option State) := s.map (fun x => x.persons.map (·.capGain))
#guard gains ((contributeBatch (founders 1) [(0,0),(1,1)]).toOption) == some #[0,0]
#guard gains ((contributeBatch (founders 1) [(1,1),(0,0)]).toOption) == some #[0,0]
#guard gains (do let s ← contribute (founders 1) 0 0; contribute s 1 1) == some #[0,0]
#guard gains ((contributeBatch (founders 2) [(0,0),(1,1)]).toOption) == some #[60,60]
#guard gains ((contributeBatch (founders 2) [(1,1),(0,0)]).toOption) == some #[60,60]
#guard ((contributeBatch (founders 1) [(0,0),(0,0)]).toOption).isNone
end Legal.USTax.Hunt.Partnership
