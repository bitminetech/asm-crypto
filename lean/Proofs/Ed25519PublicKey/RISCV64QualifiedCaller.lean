import Proofs.Ed25519PublicKey.RISCV64QualifiedSail
import Proofs.Ed25519FePow.RISCV64FreshMul

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr Reg Access reg_advance reg_put reg_zero)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot frameSlots frameSlot_index)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def opened (s : CPU) := execute save s
def enteredExpand (s : CPU) := execute expandCode (opened s)

theorem open_arguments (base : Addr) (s : CPU) (entry : s.pc = base) :
    let out := enteredExpand s
    out.pc = expandBase base ∧ out.reg 1#5 = base + 38#64 ∧ out.reg 2#5 = s.reg 2#5 - 304#64 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 2#5 - 304#64 ∧ out.reg 8#5 = s.reg 11#5 := by
  let saved := opened s
  have abi := caller_enter_execution s 192
  have regs : saved.regs = (s.put 2#5 (reservedStack s 192)).regs := abi.1
  have sp : saved.reg 2#5 = s.reg 2#5 - 304#64 := by
    unfold CPU.reg
    rw [regs]
    change (s.put 2#5 (reservedStack s 192)).reg 2#5 = _
    rw [reg_put, if_neg (by decide), if_pos rfl]
    rfl
  have reg (r : Reg) (other : r ≠ 2#5) : saved.reg r = s.reg r := by
    unfold CPU.reg
    rw [regs]
    change (s.put 2#5 (reservedStack s 192)).reg r = _
    rw [reg_put, if_neg other]
    split
    · rename_i zero
      subst r
      exact (reg_zero s).symm
    · simp only [CPU.reg, if_neg (show r ≠ 0 from by assumption)]
  have pc : saved.pc = base + 28#64 := abi.2.1.trans (congrArg (· + 28#64) entry)
  have args := expandArguments saved
  have keepSP := Crypto.Ed25519.FePow.RISCV64.execute_keeps_register expandCode saved 2#5 (by decide +kernel)
  exact ⟨args.2.2.2.1.trans (by rw [pc, BitVec.add_assoc]; rfl),
    args.2.2.2.2.1.trans (by rw [pc, BitVec.add_assoc]; rfl), keepSP.trans sp,
    args.1.trans (reg _ (by decide)), args.2.1.trans sp, args.2.2.1.trans (reg _ (by decide))⟩

theorem open_saves (s : CPU) (i : Fin 13) :
    (enteredExpand s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  change (execute expandCode (opened s)).mem.read64 _ = _
  rw [(expandArguments (opened s)).2.2.2.2.2]
  exact caller_enter_saved s 192 i

def returnPrefix := returnCode.dropLast

theorem leavePaired {base s t} (left : Placement .leave base s) (right : Placement .leave base t)
    {scA scB : BorrowScope} (grantsA : ScopedPermissions scA s.mem) (grantsB : ScopedPermissions scB t.mem)
    (same : PublicFlow [0, 2] s t) :
    ∃ events, BorrowedSailTrace scA.protected s events (execute returnCode s) ∧
      BorrowedSailTrace scB.protected t events (execute returnCode t) ∧ events.length = 16 := by
  have split : returnCode = returnPrefix ++ [scalar .ret 2] := by decide +kernel
  have observed : observePolyCode returnCode s = observePolyCode returnCode t := by
    rw [split]
    exact scalarReturn_observedPublic same (by decide +kernel)
  exact ⟨_, left.native grantsA, observed.symm ▸ right.native grantsB,
    (observePolyCode_length _ _).trans (by decide +kernel)⟩

structure CallerABI (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  global : out.reg 3#5 = s.reg 3#5
  thread : out.reg 4#5 = s.reg 4#5

set_option maxHeartbeats 6500000 in
theorem return_abi (root encoded : CPU) (stack : encoded.reg 2#5 = reservedStack root 192)
    (linkEven : (root.reg 1#5).toNat % 2 = 0)
    (saved : ∀ i : Fin 13, encoded.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) =
      root.reg (frameSlot i.val).register)
    (global : encoded.reg 3#5 = root.reg 3#5) (thread : encoded.reg 4#5 = root.reg 4#5) :
    CallerABI root (execute returnCode encoded) ∧ (execute returnCode encoded).mem = encoded.mem := by
  let zero := scalar (.addi 10 0 0#64) 2
  let before := zero.step encoded
  have sameMem : before.mem = encoded.mem := rfl
  have sameSP : before.reg 2#5 = encoded.reg 2#5 :=
    Crypto.Ed25519.FePow.RISCV64.execute_keeps_register [zero] encoded 2#5 (by decide +kernel)
  have returnStack := sameSP.trans stack
  have top : before.reg 2#5 + BitVec.ofNat 64 192 = savedBase root := by
    rw [returnStack, reservedStack, savedBase]
    change root.reg 2#5 - 304#64 + 192#64 = root.reg 2#5 - 112#64
    bv_omega
  have status : before.reg 10#5 = 0#64 := by
    change (encoded.put 10#5 (encoded.reg 0#5 + 0#64) |>.advance 2).reg 10#5 = _
    rw [reg_advance, reg_put, if_neg (by decide : (10#5 : Reg) ≠ 0), if_pos rfl,
      BitVec.add_zero]
    exact reg_zero encoded
  have origLink : encoded.mem.read64 (savedBase root) = root.reg 1#5 := by
    simpa using saved ⟨0, by decide⟩
  have eval : execute returnCode encoded = execute (callerLeave 192) before := by
    simp only [returnCode, before, zero, Crypto.Poly1305.RISCV64.execute, List.foldl_cons]
  rw [eval]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (caller_return_memory _ _).trans sameMem⟩
  · rw [caller_return_stack, returnStack, reservedStack, BitVec.sub_add_cancel]
  · rw [caller_return_pc, top, sameMem, origLink]
    exact align_link _ linkEven
  · exact (Crypto.Ed25519.FePow.RISCV64.execute_keeps_register (callerLeave 192) before 10#5 (by decide +kernel)).trans status
  · intro i
    have slots : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have member : frameSlot i.val ∈ frameSlots := by
      rw [slots]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [caller_return_slot 192 before _ member, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, top, sameMem]
    exact saved i
  · rw [← eval]
    exact (Crypto.Ed25519.FePow.RISCV64.execute_keeps_register returnCode encoded 3#5 (by decide +kernel)).trans global
  · rw [← eval]
    exact (Crypto.Ed25519.FePow.RISCV64.execute_keeps_register returnCode encoded 4#5 (by decide +kernel)).trans thread

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
