import Proofs.BlsG1Uncompress.X86ADXParserVerified

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)

def parserAuthority (outer : Authority) (scope : BorrowScope) (code : Val → Prop) : Authority where
  readable p := outer.readable p ∧ scope.protected p
  writable p := outer.writable p ∧ scope.exclusive p
  executable p := outer.executable p ∧ code p

theorem parser_authority_scoped (outer : Authority) (scope : BorrowScope) (code : Val → Prop)
    (contained : ∀ p, code p → scope.protected p) :
    ScopedAuthority scope (parserAuthority outer scope code) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun p h => contained p h.2⟩

theorem parser_authority_readonly (outer : Authority) (scope : BorrowScope) (code : Val → Prop)
    (separate : ∀ p, code p → ¬ scope.exclusive p) :
    ∀ p, (parserAuthority outer scope code).executable p → ¬ (parserAuthority outer scope code).writable p :=
  fun p executable writable => separate p executable.2 writable.2

private theorem parser_grants_outer {outer : Authority} {scope : BorrowScope} {code : Val → Prop} {s : Cpu} {i : Instr} {data}
    (g : PermittedAccesses (parserAuthority outer scope code) s i data) : PermittedAccesses outer s i data := by
  refine ⟨fun p h => ⟨(g.1 p h).1, (g.1 p h).2.1⟩, ?_⟩
  intro a seen p inside
  obtain ⟨address, rights⟩ := g.2 a seen p inside
  refine ⟨address, ?_⟩
  cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true, parserAuthority] at rights ⊢
  all_goals exact rights.1

/-- A child replay under restricted grants runs on the identical machine state
    under the caller grants, with exactly the same instructions and events. -/
theorem parser_replay_outer {base : Val} {outer : Authority} {scope : BorrowScope} {code : Val → Prop}
    {s t : Cpu} {events : List Event}
    (run : LinkedReplay (adxParserFamily base) (parserAuthority outer scope code) s events t) :
    LinkedReplay (adxParserFamily base) outer s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (parser_grants_outer grants) ih

end Crypto.BlsG1Uncompress.X86_64
