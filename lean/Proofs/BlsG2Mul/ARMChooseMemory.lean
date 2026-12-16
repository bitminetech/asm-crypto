import Proofs.BlsG2Mul.ARMChildSteps
import Proofs.BlsG2Mul.ARMSelectPoint

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.BlsG1Mul.ARM64 (Inspected)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsG2Add.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

theorem choose_memory (s : State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddr s i) 8 = true)
    (access : ∀ j, j < 36 →
      s.mem.canRead (s.sp + 288#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 288#64 + offset j) 8 = true)
    (apart : SourceApart (s.sp + 288#64) (s.readReg64 .x20)) :
    (chosen s).mem = writeWords s.mem (s.sp+288#64)
      (sourceWord s.mem (s.sp+288#64) (s.readReg64 .x20) (scalarBit s i)) 36 ∧
    pointValue (chosen s).mem (s.sp+288#64) =
      pointValue s.mem (if scalarBit s i then s.readReg64 .x20 else s.sp+288#64) := by
  let e := examined s
  let m := prepared s
  have probe : Inspected s e i := inspect_effect s i counter read
  have setup : SetupView e m := setup_effect e
  have bit : m.readReg64 .x10 = if scalarBit s i then 1#64 else 0#64 := by
    rw [setup.bit, probe.value]
    rfl
  have stack : m.sp = s.sp := setup.stack.trans probe.stack
  have point : m.readReg64 .x20 = s.readReg64 .x20 := setup.point.trans probe.point
  have mem : m.mem = s.mem := setup.mem.trans probe.memory
  have scratch : m.readReg64 .x14 = s.sp + 288#64 := by rw [setup.scratch, probe.stack]
  have grants : ∀ j, j < 36 →
      m.mem.canRead (m.readReg64 .x14 + offset j) 8 = true ∧
      m.mem.canRead (m.readReg64 .x20 + offset j) 8 = true ∧
      m.mem.canWrite (m.readReg64 .x14 + offset j) 8 = true := by
    intro j hj
    simpa only [mem, scratch, point] using access j hj
  have cursor : m.readReg64 .x13 = offset 0 := by simpa [offset] using setup.cursor
  have perms := selectSteps_access m (scalarBit s i) bit cursor grants
  have view := selectSteps_view m (scalarBit s i) bit cursor 36 (by decide) perms
  have separation : SourceApart (m.readReg64 .x14) (m.readReg64 .x20) := by simpa only [scratch, point] using apart
  have memEq := selectSteps_memory m (scalarBit s i) bit cursor 36 (by decide) perms
  rw [selectedMemory_words _ _ _ _ separation 36 (by decide)] at memEq
  have pointEq := selectSteps_point m (scalarBit s i) bit cursor grants separation
  simpa only [mem,scratch,point] using And.intro memEq pointEq

theorem select_platform (s : State) (n : Nat) : Platform s (selectSteps s n) := by
  induction n with
  | zero => exact Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _
  | succ n ih =>
    exact (ih.trans (decoded_register_frame keepPlatform selectWord _ (by decide +kernel))).trans
      (decoded_register_frame keepPlatform latchCode _ (by decide +kernel))

theorem choose_platform (s : State) : Platform s (chosen s) := by
  have probe := decoded_register_frame keepPlatform (examineBit.take 2) s (by decide +kernel)
  let t := runDecoded (examineBit.take 2) s
  have shift : Platform t (examined s) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro r hr
    have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp hr)
    subst r
    rfl
  exact ((probe.trans shift).trans (decoded_register_frame keepPlatform setupCode _ (by decide +kernel))).trans
    (select_platform _ 36)

#print axioms choose_platform
#print axioms choose_memory
end Crypto.BlsG2Mul.ARM64
