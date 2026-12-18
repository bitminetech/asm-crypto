import Proofs.BlsSimpleSwu.RISCVCapture
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_stack caller_return_memory)

private def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op len)

def statusOp (ok : Bool) : Op := insn (.addi 10 0 (if ok then 0 else 10)) 2

open Crypto.Poly1305.RISCV64 (scalar savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

/-- The frame offsets require full-width loads. Returning through the saved
    link discards the different intermediate PCs. -/
def leave : List Crypto.Poly1305.RISCV64.Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset 880 slot)) 4) ++
    [scalar (.addi 2#5 2#5 992#64) 4, scalar .ret 2]

namespace Wide
open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op scalar callerLeave reloadedFrame
  savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private def reloadWidth (_ : FrameSlot) : Nat := 4
private def reload : List Crypto.Poly1305.RISCV64.Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 880 slot)) (reloadWidth slot))
private def finish : List Crypto.Poly1305.RISCV64.Op := [scalar (.addi 2 2 992#64) 4, scalar .ret 2]

private def reloadStep (wide : Bool) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance (if wide then reloadWidth slot else 2)).put slot.register
    (s.mem.read64 (frameSlotAddress 880 s slot))

private theorem reload_steps (wide : Bool) (slots : List FrameSlot) (s : CPU) :
    Crypto.Poly1305.RISCV64.execute (slots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 880 slot))
      (if wide then reloadWidth slot else 2))) s = slots.foldl (reloadStep wide) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change Crypto.Poly1305.RISCV64.execute _ (reloadStep wide s slot) = _
    exact ih _

private theorem reload_rel (slots : List FrameSlot) (s t : CPU) (regs : s.regs = t.regs) (mem : s.mem = t.mem) :
    let a := slots.foldl (reloadStep true) s
    let b := slots.foldl (reloadStep false) t
    a.regs = b.regs ∧ a.mem = b.mem := by
  induction slots generalizing s t with
  | nil => exact ⟨regs,mem⟩
  | cons slot tail ih =>
    apply ih
    · have sp : s.reg 2#5 = t.reg 2#5 := by unfold CPU.reg; rw [regs]
      unfold reloadStep CPU.put frameSlotAddress
      simp [CPU.advance,sp,regs,mem]
    · exact mem

private theorem finish_effect (s : CPU) (wide : Nat) :
    Crypto.Poly1305.RISCV64.execute [scalar (.addi 2 2 992#64) wide, scalar .ret 2] s =
      { (s.advance wide).put 2 (s.reg 2+992#64) with pc := s.reg 1 &&& ~~~1#64 } := by
  let next := (s.advance wide).put 2 (s.reg 2 + 992#64)
  change ({next with pc := next.reg 1 &&& ~~~1#64} : CPU) =
    {next with pc := s.reg 1 &&& ~~~1#64}
  have link : next.reg 1 = s.reg 1 := by
    simp (config := {decide := true}) only [next, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false]
  rw [link]

private theorem release_matches (s : CPU) :
    let actual := Crypto.Poly1305.RISCV64.execute (reload ++ finish) s
    let old := Crypto.Poly1305.RISCV64.execute (callerLeave 880) s
    actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := by
  have loaded : Crypto.Poly1305.RISCV64.execute reload s = frameSlots.foldl (reloadStep true) s := reload_steps true _ _
  rw [Crypto.Poly1305.RISCV64.execute_append,loaded]
  have oldLoad : frameSlots.foldl (reloadStep false) s = reloadedFrame 880 s := rfl
  have together := reload_rel frameSlots s s rfl rfl
  rw [oldLoad] at together
  obtain ⟨eqRegs,eqMem⟩ := together
  rw [Crypto.Poly1305.RISCV64.caller_leave_execution]
  let a := frameSlots.foldl (reloadStep true) s
  let b := reloadedFrame 880 s
  have regs (r : Reg) : a.reg r = b.reg r := by unfold CPU.reg; rw [show a.regs = b.regs from eqRegs]
  rw [show finish = [scalar (.addi 2 2 992#64) 4, scalar .ret 2] from rfl,finish_effect]
  change ((a.advance 4).put 2 (a.reg 2+992#64)).regs = ((b.advance 2).put 2 (b.reg 2+992#64)).regs ∧
    a.mem = b.mem ∧ a.reg 1 &&& ~~~1#64 = b.reg 1 &&& ~~~1#64
  exact ⟨by unfold CPU.put CPU.advance; simp [regs 2#5,show a.regs = b.regs from eqRegs],eqMem,by rw [regs 1]⟩


private theorem same_cpu {a b : CPU} (regs : a.regs = b.regs) (mem : a.mem = b.mem) (pc : a.pc = b.pc) : a = b := by
  cases a
  cases b
  simp_all

theorem leave_effect (s : CPU) :
    Crypto.Poly1305.RISCV64.execute leave s = Crypto.Poly1305.RISCV64.execute (callerLeave 880) s := by
  have h := release_matches s
  exact same_cpu h.1 h.2.1 h.2.2

end Wide

def finish (ok : Bool) : List Op := statusOp ok :: leave.map Op.core

def returned (ok : Bool) (s : CPU) : CPU := execute (finish ok) s

theorem return_shapes :
    (code.drop 124).take 16 = finish true ∧ code.drop 140 = finish false := by
  decide +kernel

theorem finish_code (ok : Bool) : finish ok <:+: code := by
  cases ok <;> decide +kernel

theorem status_effect (ok : Bool) (s : CPU) :
    (statusOp ok).step s = (s.advance 2).put 10#5 (if ok then 0#64 else 10#64) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases ok <;> simp [statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

private theorem returned_exec (ok : Bool) (s : CPU) :
    returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 880) ((statusOp ok).step s) := by
  unfold returned finish
  change execute ([statusOp ok] ++ leave.map Op.core) s = _
  rw [execute_append, lift_execute, Wide.leave_effect]
  rfl

theorem returned_address (ok : Bool) (s : CPU) :
    (returned ok s).pc = s.mem.read64 (s.reg 2#5 + 880#64) &&& ~~~(1#64) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 10#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_pc, status_effect]
  change t.mem.read64 (t.reg 2#5 + 880#64) &&& ~~~(1#64) = _
  rw [sp, mem]

theorem returned_saved (ok : Bool) (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot)
    (present : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots) :
    (returned ok s).reg slot.register =
      s.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 880 s slot) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 10#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_slot _ _ _ present, status_effect]
  change t.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 880 t slot) = _
  rw [mem, Crypto.Poly1305.RISCV64.frameSlotAddress, sp]
  rfl

theorem returned_effect (ok : Bool) (s : CPU) :
    (returned ok s).reg 10#5 = (if ok then 0#64 else 10#64) ∧
    (returned ok s).reg 2#5 = s.reg 2#5 + 992#64 ∧
    (returned ok s).mem = s.mem := by
  let mid := (statusOp ok).step s
  have exec : returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 880) mid := by
    exact returned_exec ok s
  have saved : ∀ op ∈ (callerLeave 880).map Op.core, op.registerTarget ≠ some 10#5 := by decide +kernel
  have midStack : mid.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have midMemory : mid.mem = s.mem := by simp [mid, status_effect, CPU.put, CPU.advance]
  refine ⟨?_, ?_, ?_⟩
  · rw [exec, ← lift_execute]
    change (Crypto.AES128CTR.RISCV64.runDecoded ((callerLeave 880).map Op.core) mid).reg 10#5 = _
    rw [run_keeps_register _ _ _ saved]
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put]
  · rw [exec, caller_return_stack, midStack]
  · rw [exec, caller_return_memory, midMemory]

/-- Entry registers are restored from the same spill area through both epilogues. -/
structure RestoredSlots (frame : Addr) (out : CPU) : Prop where
  address : out.pc = out.mem.read64 (frame + 880#64) &&& ~~~(1#64)
  register : ∀ slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots, out.reg slot.register =
    out.mem.read64 (frame + Crypto.Poly1305.RISCV64.savedOffset 880 slot)

theorem restored_slots (ok : Bool) (s : CPU) {frame : Addr} (stack : s.reg 2#5 = frame) :
    RestoredSlots frame (returned ok s) := by
  have mem := (returned_effect ok s).2.2
  refine ⟨?_, ?_⟩
  · rw [returned_address, mem, stack]
  · intro slot hit
    rw [returned_saved ok s slot hit, mem, Crypto.Poly1305.RISCV64.frameSlotAddress, stack]

#print axioms Wide.leave_effect
#print axioms return_shapes
#print axioms finish_code
#print axioms status_effect
#print axioms returned_address
#print axioms returned_saved
#print axioms returned_effect
#print axioms restored_slots

end Crypto.BlsSimpleSwu.RISCV64
