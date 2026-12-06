import Proofs.AES128GCMAD.ARMCapacity
import Proofs.AES128GCMAD.ARMShort

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem savedRegister read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller reserveLocals)

structure OpenEntryAccess (s : State) : Prop extends ShortInputAccess s where
  outputRead : s.mem.canRead (s.readReg64 .x4) 8 = true
  outputOutsideFrame : ∀ i : Fin 8,
    96 ≤ ((s.readReg64 .x4 + BitVec.ofNat 64 i.val) - savedFrame s).toNat

def prologueAndGuards (s : State) : State := preAuthGuard (runDecoded (callerEnter locals) s)

def rejectedBeforeAuth (s : State) : State :=
  runDecoded (callerLeave locals) (prologueAndGuards s)

set_option maxRecDepth 5000 in
theorem reject_before_auth (s : State) (access : OpenEntryAccess s)
    (rejected : (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16 ∨
      (s.mem.read64 (s.readReg64 .x4)).toNat < 24 + ((s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat - 16)) :
    let out := rejectedBeforeAuth s
    (prologueAndGuards s).pc = s.pc + 0x188#64 ∧
      out.readReg64 .x0 = (if (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16 then 3#64 else 1#64) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p : BitVec 64, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  let entered := reserveLocals (enteredState s 96#64) locals
  have prologue : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have memory : entered.mem = frameMem s 96#64 := rfl
  have src : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have dst : entered.readReg64 .x4 = s.readReg64 .x4 := rfl
  have pc : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = s.pc + 32#64
    simp [BitVec.add_assoc]
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [memory, src]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have output : entered.mem.canRead (entered.readReg64 .x4) 8 = true := by
    rw [memory, dst]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have sealed : entered.mem.read64 (entered.readReg64 .x2 + 16#64) =
      s.mem.read64 (s.readReg64 .x2 + 16#64) := by
    rw [memory, src]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame i)
  have capacity : entered.mem.read64 (entered.readReg64 .x4) = s.mem.read64 (s.readReg64 .x4) := by
    rw [memory, dst]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame i)
  let branched := preAuthGuard entered
  obtain ⟨branch, code, bodyMemory, bodyStack, bodyStatus⟩ := pre_auth_guard_effect entered input output
  change branched.pc = _ at branch
  have exit : branched.pc = s.pc + 0x188#64 := by
    rw [branch, sealed, capacity, if_pos rejected, pc]
    simp [BitVec.add_assoc]
  have atFrame : branched.sp + locals.zeroExtend 64 = savedFrame s := by
    rw [bodyStack]
    change savedFrame s - 816#64 + 816#64 = savedFrame s
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  obtain ⟨unchanged, link, stack, status, frame, saved, outside⟩ :=
    restore_after_guard s branched access.toShortInputAccess atFrame (bodyMemory.trans memory)
  unfold rejectedBeforeAuth prologueAndGuards
  rw [prologue]
  refine ⟨exit, unchanged.trans ?_, link, stack, status.trans bodyStatus, frame, saved, outside⟩
  rw [code, sealed]

end Crypto.AES128GCMAD.ARM64
