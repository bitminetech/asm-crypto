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

open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpCanonical.X86_64 (wideStack)

def adxParserCode (base : Val) (p : Val) : Prop :=
  (codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p

theorem adx_parser_code_protected (base : Val) (s : Cpu) :
    ∀ p, adxParserCode base p → (scope base s).protected p := by
  intro p code
  rcases code with first | second
  · exact Or.inl (Or.inl first)
  · exact Or.inl (Or.inr (Or.inl second))

/-- Child code separation follows from its actual code, stack and output
    regions, without requiring global executable/writable separation. -/
theorem adx_parser_code_separate {base : Val} (s : Cpu)
    (stackCode : (wideStack s).Disjoint (codeRegion base))
    (stackCallee : (wideStack s).Disjoint (multiplyCodeRegion base))
    (outputCode : (outputRegion s).Disjoint (codeRegion base))
    (outputCallee : (outputRegion s).Disjoint (multiplyCodeRegion base)) :
    ∀ p, adxParserCode base p → ¬ (scope base s).exclusive p := by
  intro p code exclusive
  have ownedWide : (ownedStack s).Contains p → (wideStack s).Contains p := by
    intro owned
    change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 168 at owned
    change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 176
    omega
  rcases code with first | second <;> rcases exclusive with stack | output
  · exact stackCode p ⟨ownedWide stack, first⟩
  · exact outputCode p ⟨output, first⟩
  · exact stackCallee p ⟨ownedWide stack, second⟩
  · exact outputCallee p ⟨output, second⟩

end Crypto.BlsG1Uncompress.X86_64
