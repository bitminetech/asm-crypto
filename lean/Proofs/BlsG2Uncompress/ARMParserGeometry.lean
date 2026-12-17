import Proofs.BlsG2Uncompress.ARMLocalMemory

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)

/-- The wire order is imaginary then real. The in-memory Fp2 order is real then imaginary. -/
def parseSite (high : Bool) : CallSite := if high then .parseHigh else .parseLow
def sourceOffset (high : Bool) : Nat := if high then 1616 else 1664
def resultOffset (high : Bool) : Nat := if high then 1376 else 1328
def parseSource (high : Bool) (s : State) := regionSlice (frame s) (sourceOffset high) 48
def parseResult (high : Bool) (s : State) := regionSlice (frame s) (resultOffset high) 48

theorem parse_source_base (high : Bool) (s : State) :
    (parseSource high s).base = workingStack s + (if high then 288#64 else 336#64) := by
  cases high <;> simp only [parseSource, sourceOffset, Bool.false_eq_true, if_false, if_true, frame]
  all_goals
    rw [stackRegion_slice _ _ _ _ (by decide)]
    unfold workingStack
    bv_omega

theorem parse_result_base (high : Bool) (s : State) :
    (parseResult high s).base = workingStack s + (if high then 48#64 else 0#64) := by
  cases high <;> simp only [parseResult, resultOffset, Bool.false_eq_true, if_false, if_true, frame]
  all_goals
    rw [stackRegion_slice _ _ _ _ (by decide)]
    unfold workingStack
    bv_omega

theorem parse_source_aligned {base : Address} (c : Invocation base) (high : Bool) :
    (parseSource high c.cpu).base.toNat % 8 = 0 := by
  have a := x_aligned c
  rw [x_base] at a
  rw [parse_source_base, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, a]
  cases high <;> decide

theorem parse_result_aligned {base : Address} (c : Invocation base) (high : Bool) :
    (parseResult high c.cpu).base.toNat % 8 = 0 := by
  have a := x_aligned c
  rw [x_base] at a
  rw [parse_result_base, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, a]
  cases high <;> decide

structure ParserGeometry (high : Bool) (origin entry : State) : Prop where
  source : Crypto.BlsFpFromBytes.StandardARM64.inputRegion entry = parseSource high origin
  destination : Crypto.BlsFpFromBytes.StandardARM64.outputRegion entry = parseResult high origin
  stack : Crypto.BlsFpFromBytes.StandardARM64.stackRegion entry = parserFrame origin

theorem parser_geometry {base : Address} {origin s : State} (high : Bool)
    (here : s.pc = base + BitVec.ofNat 64 (parseSite high).start)
    (stack : s.sp = workingStack origin) : ParserGeometry high origin (entered (parseSite high) s) := by
  have call := entered_effect (parseSite high) base s here
  constructor
  · change (⟨(entered (parseSite high) s).readReg64 .x0, 48⟩ : Region) = ⟨(parseSource high origin).base, 48⟩
    rw [call.first, parse_source_base, ← stack]
    cases high <;> rfl
  · change (⟨(entered (parseSite high) s).readReg64 .x1, 48⟩ : Region) = ⟨(parseResult high origin).base, 48⟩
    rw [call.second, parse_result_base, ← stack]
    cases high <;> simp only [parseSite, Bool.false_eq_true, if_false, if_true, CallSite.second, BitVec.add_zero]
    rfl
  · rw [Crypto.BlsFpFromBytes.StandardARM64.stackRegion, call.stack, stack, workingStack,
      BitVec.sub_sub, parserFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

#print axioms parse_source_base
#print axioms parse_result_base
#print axioms parse_source_aligned
#print axioms parse_result_aligned
#print axioms parser_geometry

end Crypto.BlsG2Uncompress.ARM64
