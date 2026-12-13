import Proofs.KzgValidateG1.RISCVRoute

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp2Sgn0.RISCV64 (lift_execute)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)
open Crypto.Poly1305.RISCV64 (savedBase frameSlotAddress callerLeave caller_leave_execution
  reloadedFrame reloaded_stack reloaded_slot reloaded_memory)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.BlsG1InSubgroup.RISCV64 (RegionCells)
open Crypto.BlsKeyValidatePoint.RISCV64 (slot_index_bound)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

def savedImage (s : CPU) : CPU :=
  s.write (writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13)

def Saved (s t : CPU) : Prop := RegionCells (saved s) (savedImage s) t

theorem saved_route {s t : CPU} (frame : ScanFrame (runDecoded capture s) t) : Saved s t := by
  have cap := capture_effect s
  intro p hp
  have mem : t.mem = (savedImage s).mem := frame.memory.trans cap.memory
  exact congrArg (·.cells p) mem

theorem saved_child_disjoint {base : Addr} {s t : CPU} (r : Resources base s) (entry : Arrival base s t)
    (p : Addr) (hit : (saved s).Contains p)
    (wrote : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).exclusive p) : False := by
  obtain ⟨stack, _, dst⟩ := child_regions entry
  rcases wrote with stk | out
  · exact slices_disjoint (fullStack s) 0 2768 2768 104 (stack_valid r)
      (by decide) (by decide : 2768 + 104 ≤ 2880) (by decide) (by decide) p ⟨stack ▸ stk, hit⟩
  · exact r.stackOutput p ⟨saved_inside r hit, dst ▸ out⟩

theorem saved_frame_word {base : Addr} {s t : CPU} (r : Resources base s) (same : Saved s t)
    (sp : t.reg 2#5 = savedBase s) (slot : FrameSlot) (member : slot ∈ frameSlots) :
    t.mem.read64 (frameSlotAddress 0 t slot) = s.reg slot.register := by
  have index := slot_index_bound slot member
  have fixed : slot = frameSlot slot.index := by
    have all : ∀ a ∈ frameSlots, a = frameSlot a.index := by decide +kernel
    exact all slot member
  have cells := same.word (saved_valid r) (8 * slot.index) (by change 8 * slot.index + 8 ≤ 104; omega)
  have address : frameSlotAddress 0 t slot = (saved s).base + BitVec.ofNat 64 (8 * slot.index) := by
    rw [saved_base, frameSlotAddress, sp]
    simp [Crypto.Poly1305.RISCV64.savedOffset]
  rw [address, cells, saved_base]
  exact (writeWords_word s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13
    slot.index index (by decide)).trans (congrArg (fun f : FrameSlot => s.reg f.register) fixed.symm)

structure Returned (s before out : CPU) : Prop where
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = s.reg slot.register
  gp : out.reg 3#5 = before.reg 3#5
  tp : out.reg 4#5 = before.reg 4#5
  status : out.reg 10#5 = before.reg 10#5
  memory : out.mem = before.mem

theorem restored {base : Addr} {s t : CPU} (r : Resources base s) (same : Saved s t)
    (sp : t.reg 2#5 = savedBase s) : Returned s t (runDecoded restore t) := by
  let frame := reloadedFrame 0 t
  have shape : runDecoded restore t =
      { (frame.advance 2).put 2#5 (frame.reg 2#5 + 112#64) with
        pc := frame.reg 1#5 &&& ~~~(1#64) } := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute restore t = _
    rw [restore, lift_execute]
    exact caller_leave_execution t 0
  have link : frame.reg 1#5 = s.reg 1#5 :=
    (reloaded_slot 0 t ⟨0,1#5⟩ (by decide +kernel)).trans
      (saved_frame_word r same sp ⟨0,1#5⟩ (by decide +kernel))
  have stable (reg : Crypto.RISCV64.Reg)
      (none : ∀ op ∈ restore, Crypto.AES128CTR.RISCV64.Op.registerTarget op ≠ some reg) :
      (runDecoded restore t).reg reg = t.reg reg :=
    Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ none
  have frameSp : frame.reg 2#5 = s.reg 2#5 - 112#64 := (reloaded_stack 0 t).trans sp
  have frameMem : frame.mem = t.mem := reloaded_memory 0 t
  have frameSlotsEq slot (hs : slot ∈ frameSlots) : frame.reg slot.register = s.reg slot.register :=
    (reloaded_slot 0 t slot hs).trans (saved_frame_word r same sp slot hs)
  change runDecoded restore t = { (frame.advance 2).put 2#5 (frame.reg 2#5 + 112#64) with
    pc := frame.reg 1#5 &&& ~~~(1#64) } at shape
  clear_value frame
  refine ⟨?_, ?_, ?_, stable 3#5 (by decide +kernel), stable 4#5 (by decide +kernel),
    stable 10#5 (by decide +kernel), ?_⟩
  · rw [shape]
    change frame.reg 1#5 &&& ~~~(1#64) = _
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ r.link
  · rw [shape]
    change ((frame.advance 2).put 2#5 (frame.reg 2#5 + 112#64)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    simp [frameSp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro slot hs
    rw [shape]
    change ((frame.advance 2).put 2#5 (frame.reg 2#5 + 112#64)).reg slot.register = _
    have regTwo := (Crypto.Poly1305.RISCV64.frame_slot_registers slot hs).2
    have regZero : slot.register ≠ 0 := (Crypto.Poly1305.RISCV64.frame_slot_registers slot hs).1
    rw [Crypto.RISCV64.reg_put, if_neg regZero, if_neg regTwo, Crypto.RISCV64.reg_advance]
    exact frameSlotsEq slot hs
  · rw [shape]
    exact frameMem

end Crypto.KzgValidateG1.RISCV64
