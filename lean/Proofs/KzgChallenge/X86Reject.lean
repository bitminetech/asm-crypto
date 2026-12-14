import Proofs.KzgChallenge.X86Capacity
import Proofs.HMACSHA256.X86FrameMemory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

namespace Crypto.Kzg.Challenge.X86_64.Qualified

open X86
open Crypto.HMACSHA256.X86_64 (decodeRange runRange saveCode enter_frame enteredFrame
  entered_frame_register entered_frame_stack entered_frame_pc entered_frame_live
  savedBase savedOffset frame_saved_outside frame_saved_word returnCode return_run
  restoredState restored_stack_and_link restored_status restored_register restored_live)

def rejectOps : List Instr := saveCode .key ++ guardCode ++ rejectCode

private theorem set_status (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ s =
      { s with regs := s.regs.set .rax 1#64, rip := s.rip + 5#64 } := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView]
  rfl

private theorem saved_read (s : Cpu) (address : Val)
    (outside : ∀ j < 8, 48 ≤ (address + BitVec.ofNat 64 j - savedBase s).toNat) :
    (enteredFrame .key s).mem.readSize .q address = s.mem.readSize .q address := by
  exact Mem.readN_congr _ _ _ 8 (fun j hj => frame_saved_outside .key s _ (outside j hj))

theorem reject_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 164#64) = true)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (capacityOutside : ∀ j < 8, 48 ≤ (s.regs.get .rdx + BitVec.ofNat 64 j - savedBase s).toNat)
    (short : (s.mem.readSize .q (s.regs.get .rdx)).toNat < 131240) :
    let out := X86.run rejectOps s
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.ms = none ∧
      out.regs.get .rax = 1#64 ∧
      (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → out.mem.read p = s.mem.read p) := by
  let entered := enteredFrame .key s
  have beginRun : X86.run (saveCode .key) s = entered := by
    have prologue := enter_frame .key s live
    rw [runRange, Crypto.HMACSHA256.X86_64.prologue_decoded] at prologue
    exact Option.some.inj prologue
  have enterPC : entered.rip = s.rip + 14#64 := entered_frame_pc .key s
  have enterSP : entered.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [entered_frame_stack, BitVec.sub_sub]
    rfl
  have enterLive : entered.ms = none := (entered_frame_live .key s).trans live
  have enterCapacity : entered.mem.readSize .q (entered.regs.get .rdx) =
      s.mem.readSize .q (s.regs.get .rdx) := by
    rw [entered_frame_register .key s .rdx (by decide)]
    exact saved_read s _ capacityOutside
  have validTarget : canonical (entered.rip + 150#64) = true := by
    rw [enterPC]
    simpa only [BitVec.add_assoc] using target
  let guard := X86.run guardCode entered
  have checkRun := guard_effect entered enterLive validTarget
  change guard = _ at checkRun
  rw [enterCapacity, if_pos short] at checkRun
  have guardLive : guard.ms = none := by rw [checkRun]; exact enterLive
  let marked := step ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ guard
  have markedExact : marked = { guard with regs := guard.regs.set .rax 1#64, rip := guard.rip + 5#64 } :=
    set_status guard guardLive
  have markedLive : marked.ms = none := by rw [markedExact]; exact guardLive
  have markedSP : marked.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [markedExact]
    change (guard.regs.set .rax 1#64).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), checkRun]
    exact enterSP
  have markedMem : marked.mem = entered.mem := by rw [markedExact, checkRun]
  have incoming : marked.mem.readSize .q (marked.regs.get .rsp + 8#64 + 48#64) =
      s.mem.readSize .q (s.regs.get .rsp) := by
    rw [markedMem, markedSP, BitVec.add_assoc, show 8#64 + 48#64 = 56#64 by decide, BitVec.sub_add_cancel]
    apply saved_read
    intro j hj
    have offset : s.regs.get .rsp + BitVec.ofNat 64 j - savedBase s = BitVec.ofNat 64 (48 + j) := by
      unfold savedBase
      rw [BitVec.ofNat_add]
      bv_omega
    rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have final : X86.run rejectOps s = restoredState marked 8#64 4 := by
    change X86.run (returnCode 8#64 4)
      (step ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ (X86.run guardCode (X86.run (saveCode .key) s))) = _
    rw [beginRun]
    exact return_run marked _ _ markedLive (by rw [incoming]; exact link)
  dsimp only
  rw [final]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link marked 8#64 4
  refine ⟨pc.trans incoming, ?_, (restored_live _ _ _).trans markedLive, ?_, ?_, ?_⟩
  · rw [sp, markedSP]
    bv_omega
  · rw [restored_status, markedExact]
    change (guard.regs.set .rax 1#64).get .rax = 1#64
    exact Regs.get_set_same _ _ _
  · intro i
    rw [restored_register, markedMem, markedSP]
    have sameBase : s.regs.get .rsp - 56#64 + 8#64 = savedBase s := by unfold savedBase; bv_omega
    rw [sameBase]
    exact frame_saved_word .key s i
  · intro p outside
    rw [memory, markedMem]
    exact frame_saved_outside .key s p outside

#print axioms reject_effect

end Crypto.Kzg.Challenge.X86_64.Qualified
