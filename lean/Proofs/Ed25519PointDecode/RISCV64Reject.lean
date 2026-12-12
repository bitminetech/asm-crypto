import Proofs.Ed25519PointDecode.RISCV64Entry

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Instruction reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk callerLeave caller_leave_execution
  caller_return_pc caller_return_memory caller_return_stack caller_return_slot frameSlotAddress
  reloadedFrame reloadSlot)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

def rejectStatus : Op := scalar (.addi 10 0 5#64) 2

theorem reject_decodes :
    (instructions.drop 201).mapM decodeChunk = some (rejectStatus :: callerLeave 352) := by
  decide +kernel

theorem reload_keeps_status (locals : Nat) (s : CPU) :
    (reloadedFrame locals s).reg 10#5 = s.reg 10#5 := by
  have keep (slots : List FrameSlot) (t : CPU) (away : ∀ slot ∈ slots, slot.register ≠ 10#5) :
      (slots.foldl (reloadSlot locals) t).reg 10#5 = t.reg 10#5 := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih _ (fun q h => away q (List.mem_cons_of_mem _ h)),
        reloadSlot, reg_put, if_neg (by decide : 10#5 ≠ 0), if_neg (Ne.symm (away _ List.mem_cons_self)),
        reg_advance]
  exact keep frameSlots s (by decide +kernel)

attribute [local irreducible] callerLeave reloadedFrame

set_option maxHeartbeats 2000000 in
theorem rejectReturn_effect (s : CPU) :
    let t := execute (rejectStatus :: callerLeave 352) s
    t.pc = s.mem.read64 (s.reg 2#5 + 352#64) &&& ~~~(1#64) ∧ t.mem = s.mem ∧
    t.reg 10#5 = 5#64 ∧ t.reg 2#5 = s.reg 2#5 + 464#64 ∧
    ∀ slot ∈ frameSlots, t.reg slot.register = s.mem.read64 (frameSlotAddress 352 s slot) := by
  let withStatus := rejectStatus.step s
  have known : withStatus.reg 10#5 = 5#64 := by
    simp [withStatus, rejectStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    exact Crypto.RISCV64.reg_zero s
  have sameSp : withStatus.reg 2#5 = s.reg 2#5 := by
    simp (config := { decide := true }) [withStatus, rejectStatus, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  have sameMem : withStatus.mem = s.mem := rfl
  dsimp only
  rw [show execute (rejectStatus :: callerLeave 352) s = execute (callerLeave 352) withStatus from rfl]
  refine ⟨(caller_return_pc 352 withStatus).trans ?_, (caller_return_memory 352 withStatus).trans sameMem,
    ?_, (caller_return_stack 352 withStatus).trans ?_, ?_⟩
  · rw [sameMem, sameSp]
  · rw [caller_leave_execution]
    change ((reloadedFrame 352 withStatus).advance 2 |>.put 2#5 _).reg 10#5 = 5#64
    rw [reg_put, if_neg (by decide : 10#5 ≠ 0), if_neg (by decide : 10#5 ≠ 2#5),
      reg_advance, reload_keeps_status, known]
  · rw [sameSp]
  · intro slot member
    rw [caller_return_slot _ _ _ member, frameSlotAddress, sameMem, sameSp]
    rfl

end Crypto.Ed25519.PointDecode.RISCV64
