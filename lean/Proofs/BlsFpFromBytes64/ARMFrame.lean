import Proofs.BlsFpFromBytes64.ARMInvocation
import Proofs.BlsFpFromBytes64.ARMDecode

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (run_append enter_caller reserveLocals)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)

def captured (s : State) : State := runDecoded capture s

structure Pointers (initial current : State) : Prop where
  input : current.readReg64 .x20 = (input initial).base
  result : current.readReg64 .x19 = (output initial).base
  localStack : current.sp = (low initial).base

structure Captured (initial current : State) : Prop where
  pointers : Pointers initial current
  memory : current.mem = frameMem initial 96#64
  pc : current.pc = initial.pc + 40#64
  live : current.status = initial.status

theorem aligned_sub (sp amount : Word) (aligned : sp &&& 15#64 = 0#64)
    (whole : amount &&& 15#64 = 0#64) : (sp - amount) &&& 15#64 = 0#64 := by
  have a := congrArg BitVec.toNat aligned
  have b := congrArg BitVec.toNat whole
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and] at a b ⊢
  change sp.toNat &&& (2 ^ 4 - 1) = 0 at a
  change amount.toNat &&& (2 ^ 4 - 1) = 0 at b
  change (sp - amount).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod] at a b ⊢
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 64)]
  have bound := amount.isLt
  omega

theorem saved_inside {base : Word} (c : Invocation base) (p : Word) :
    (saved c.cpu).Contains p → (stack c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 272; decide) p

theorem frame_write {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_address]
  exact caller_region_write _ _ (saved_valid c)
    (fun p inside => c.stackWrite p (saved_inside c p inside)) _ _
    (by have := i.isLt; change _ ≤ 96; omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect {base : Word} (c : Invocation base) : Captured c.cpu (captured c.cpu) := by
  have aligned : c.cpu.sp &&& 15#64 = 0#64 := beq_iff_eq.mp c.alignedStack
  rw [captured, capture, run_append, enter_caller _ _ c.alignedStack (aligned_sub _ _ aligned (by decide)) (frame_write c)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [input, output, low_address, enteredState, reserveLocals, runDecoded, move,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, RegFile.read, RegFile.write,
      BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsFpFromBytes64.ARM64
