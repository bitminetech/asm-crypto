import Proofs.Ed25519Freeze.ARM64Code
import Proofs.Ed25519Freeze.WordReduction
import Proofs.Poly1305.ARM64Emit

namespace Crypto.Ed25519.Freeze.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words addLimbs)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (addWithCarry64_word)

def outputWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def offsetWords (s : Arm64.State) : Words :=
  ⟨s.readReg64 .x13, s.readReg64 .x15, s.readReg64 .x16, s.readReg64 .x17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem addOffset_effect (s : Arm64.State) :
    let out := runDecoded addOffset s
    offsetWords out = addSmall (outputWords s) 19 ∧ outputWords out = outputWords s := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [addOffset, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, outputWords, offsetWords,
    addSmall, addLimbs, result, carry]

private theorem top_test (w : Word) :
    ((w &&& 0x8000000000000000#64) ≠ 0) ↔ topBit w = 1 := by
  have highMask : w &&& 0x8000000000000000#64 =
      (w >>> (63 : Nat)) <<< (63 : Nat) := by bv_kernel
  rw [highMask]
  change ¬((w >>> (63 : Nat)) <<< (63 : Nat) = 0#64) ↔ topBit w = 1
  simp only [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, topBit]
  change ¬(w.toNat / 2 ^ 63 * 2 ^ 63 % 2 ^ 64 = 0) ↔ w.toNat / 2 ^ 63 = 1
  have bound := w.isLt
  omega

private theorem pstate_gpr (s : Arm64.State) (r : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr r) v).pstate = s.pstate := by
  cases s
  simp [Arm64.State.writeReg64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem select_effect (s : Arm64.State) :
    outputWords (runDecoded select s) =
      if topBit (offsetWords s).high = 1 then clearHigh (offsetWords s) else outputWords s := by
  simp (config := {decide := true}) [select, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.execCondSelect, Arm64.evalLogical, Arm64.ConditionHolds,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
    Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
    outputWords, offsetWords, clearHigh, clearTop, pstate_gpr]
  by_cases high : topBit (s.readReg64 .x17) = 1
  · have test := (top_test (s.readReg64 .x17)).2 high
    simp_all [Arm64.Reg.x17]
  · have test : s.readReg64 .x17 &&& 0x8000000000000000#64 = 0 := by
      by_contra h
      exact high ((top_test (s.readReg64 .x17)).1 h)
    simp_all [Arm64.Reg.x17]

end Crypto.Ed25519.Freeze.ARM64
