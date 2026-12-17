import Proofs.BlsG1Uncompress.RISCVFiniteParserAcceptPair
import Proofs.BlsG1Uncompress.RISCVFiniteParserRejectPair
import Proofs.BlsG1Uncompress.RISCVParserAcceptBound
import Proofs.BlsG2Uncompress.RISCVFiniteParserReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_mem restricted_read64 poly_restore_replay)
open Crypto.BlsG1Uncompress.RISCV64 (StandardParserCaller parserChild parserChild_seen
  parser_accept_return parser_accept_saved parser_accept_output parser_accept_bound
  parser_reject_return standard_parser_accept_restore poly_replay_length)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpFromBytes.StandardRISCV64
open Crypto.BlsFpCanonical.RISCV64 (savedReg)

variable {atPC : Addr} {s t out : CPU}

def parserInput (s : CPU) := (readLimbs s.mem (s.reg 10#5)).bytes

def parserLimit : Nat :=
  transfer.length + Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length +
    (tail 0).length + rejectProgram.length

inductive ParserRun (atPC : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | reject {events out}
      (path : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions
        atPC s rejectProgram events out) : ParserRun atPC s events out
  | accept {a b d first second out}
      (start : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions
        atPC s transfer a first)
      (mul : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions
        (multiplyBase atPC) first Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode b second)
      (finish : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions
        atPC second (tail 0) d out) : ParserRun atPC s (a ++ b ++ d) out

theorem ParserRun.bound {events} (run : ParserRun atPC s events out) : events.length ≤ parserLimit := by
  cases run with
  | reject path =>
    rw [poly_replay_length path, parserLimit]
    exact Nat.le_add_left _ _
  | accept start mul finish =>
    rw [List.length_append, List.length_append, poly_replay_length start, poly_replay_length mul,
      poly_replay_length finish, parserLimit]
    exact Nat.le_add_right _ _

structure Parsed (s out : CPU) : Prop where
  status : out.reg 10#5 = Crypto.BlsFpFromBytes.status (parserInput s)
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = s.reg (savedReg i)
  value : ∀ x, Crypto.BlsFpFromBytes.reference (parserInput s) = some x →
    (readLimbs out.mem (s.reg 11#5)).bytes = x ∧
    (readLimbs out.mem (s.reg 11#5)).value < Crypto.BlsFpNeg.modulus
  outside : ∀ p, ¬(outputRegion s).Contains p → ¬(stackRegion s).Contains p →
    out.mem.cells p = s.mem.cells p

theorem valid_input (h : StandardParserCaller atPC s) :
    (parserChild h).valid ↔ Crypto.BlsFpFromBytes.inputValue (parserInput s) < Crypto.BlsFpNeg.modulus := by
  simp only [Invocation.valid, parserInput, parserChild, inputRegion, view_register,
    view_mem, readLimbs, restricted_read64]

private theorem outside_child (h : StandardParserCaller atPC s)
    (frame : ∀ p, ¬(scope atPC (parserChild h).cpu).exclusive p → out.mem.cells p = s.mem.cells p) :
    ∀ p, ¬(outputRegion s).Contains p → ¬(stackRegion s).Contains p → out.mem.cells p = s.mem.cells p := by
  intro p x y
  apply frame
  change ¬((outputRegion (parserChild h).cpu).Contains p ∨ (stackRegion (parserChild h).cpu).Contains p)
  simpa only [parserChild, outputRegion, stackRegion, view_register] using
    (show ¬((outputRegion s).Contains p ∨ (stackRegion s).Contains p) from fun h => h.elim x y)

theorem parser_success (h : StandardParserCaller atPC s) (good : (parserChild h).valid)
    (seen : finished (parserChild h).cpu = view (scope atPC (parserChild h).cpu) out)
    (frame : ∀ p, ¬(scope atPC (parserChild h).cpu).exclusive p → out.mem.cells p = s.mem.cells p) :
    Parsed s out := by
  obtain ⟨status, pc, sp⟩ := parser_accept_return h good seen
  refine ⟨status.trans (Crypto.BlsFpFromBytes.status_valid _ ((valid_input h).mp good)).symm,
    pc, sp, parser_accept_saved h good seen, ?_, outside_child h frame⟩
  intro x hx
  exact ⟨parser_accept_output h good seen x hx, parser_accept_bound h good seen⟩

theorem parser_failure (h : StandardParserCaller atPC s) (bad : ¬(parserChild h).valid)
    (seen : rejection (parserChild h).cpu = view (scope atPC (parserChild h).cpu) out)
    (frame : ∀ p, ¬(scope atPC (parserChild h).cpu).exclusive p → out.mem.cells p = s.mem.cells p) :
    Parsed s out := by
  obtain ⟨status, pc, sp⟩ := parser_reject_return h seen
  have bound := Nat.le_of_not_gt (mt (valid_input h).mpr bad)
  refine ⟨status.trans (Crypto.BlsFpFromBytes.status_invalid _ bound).symm, pc, sp, ?_, ?_, outside_child h frame⟩
  · intro i
    have eq := congrArg (fun u : CPU => u.reg (savedReg i)) seen
    simp only [view_register] at eq
    exact eq.symm.trans (((reject_effect (parserChild h)).saved i).trans (view_register _ _ _))
  · intro x hx
    rw [Crypto.BlsFpFromBytes.reference_invalid _ bound] at hx
    cases hx

#print axioms ParserRun.bound
#print axioms valid_input
#print axioms parser_success
#print axioms parser_failure

end Crypto.BlsG2Uncompress.RISCV64
