import Proofs.Ed25519PublicKey.RISCV64PointCoreCall

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64 (wideEnter_effect wideLeave_effect wordOffset)

structure PointOperandProtected (f : PointOperation) (s : CPU) (p : Addr) : Prop where
  left : 128 ≤ (p - snapshotBase (pointDestination f s) 0).toNat
  right : f = .addition → 128 ≤ (p - snapshotBase (pointLeft f s) 128).toNat

structure PointBodyProtected (f : PointOperation) (s : CPU) (p : Addr) : Prop extends PointOperandProtected f s p where
  destination : ∀ i : Fin f.callCount, 32 ≤ (p - (f.callAt i.val).destination.address (pointOperands f s)).toNat
  multiplication : 64 ≤ (p - ((pointOperands f s).reg 2#5 - 64#64)).toNat

theorem pointSaves (f : PointOperation) (s : CPU) :
    (pointSaved f s).regs = (s.put 2#5 (reservedStack s f.locals)).regs ∧
    (pointSaved f s).mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 := by
  cases f
  · exact wideEnter_effect s 576
  · exact ⟨(caller_enter_execution s 384).1, (caller_enter_execution s 384).2.2⟩

private theorem saved_stack (f : PointOperation) (s : CPU) : (pointSaved f s).reg 2#5 = reservedStack s f.locals := by
  unfold CPU.reg
  rw [(pointSaves f s).1]
  change (s.put 2#5 (reservedStack s f.locals)).reg 2#5 = _
  simp [Crypto.RISCV64.reg_put]

private theorem capture_stack (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) :
    (pointOperands f s).reg 2#5 = reservedStack s f.locals := by
  have left := snapshot_effect (pointDestination f s) 11#5 (by decide) 0 16 (by decide) inv.left
  have first : (pointLeft f s).reg 2#5 = reservedStack s f.locals := by
    rw [pointLeft, left.preserved 2#5 (by decide)]
    have keep : (pointDestination f s).reg 2#5 = (pointSaved f s).reg 2#5 := by
      change (((pointSaved f s).advance 2).put 8#5 _).reg 2#5 = _
      simp
    exact keep.trans (saved_stack f s)
  cases f
  · have right := snapshot_effect (pointLeft .addition s) 12#5 (by decide) 128 16 (by decide) (inv.right rfl)
    rw [pointOperands, right.preserved 2#5 (by decide)]
    exact first
  · exact first

theorem pointOperand_stacks (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) :
    (pointDestination f s).reg 2#5 = reservedStack s f.locals ∧
    (pointLeft f s).reg 2#5 = reservedStack s f.locals ∧
    (pointOperands f s).reg 2#5 = reservedStack s f.locals := by
  have destination : (pointDestination f s).reg 2#5 = (pointSaved f s).reg 2#5 := by
    change (((pointSaved f s).advance 2).put 8#5 _).reg 2#5 = _
    simp
  have stack := destination.trans (saved_stack f s)
  have left := snapshot_effect (pointDestination f s) 11#5 (by decide) 0 16 (by decide) inv.left
  exact ⟨stack, (left.preserved 2#5 (by decide)).trans stack, capture_stack f s inv⟩

private theorem operands_outside (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) (p : Addr)
    (away : PointOperandProtected f s p) : (pointOperands f s).mem.cells p = (pointSaved f s).mem.cells p := by
  have left := snapshot_effect (pointDestination f s) 11#5 (by decide) 0 16 (by decide) inv.left
  have first : (pointLeft f s).mem.cells p = (pointSaved f s).mem.cells p := by
    rw [pointLeft, left.memory]
    exact writeWords_outside _ _ _ 16 p away.left
  cases f
  · have right := snapshot_effect (pointLeft .addition s) 12#5 (by decide) 128 16 (by decide) (inv.right rfl)
    rw [pointOperands, right.memory]
    exact (writeWords_outside _ _ _ 16 p (away.right rfl)).trans first
  · exact first

theorem pointFieldPrefix_outside (f : PointOperation) (s : CPU) (base p : Addr)
    (schedule : PointCallSchedule f base s)
    (output : ∀ i : Fin f.callCount, 32 ≤ (p - (f.callAt i.val).destination.address s).toNat)
    (nested : 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat)
    (n : Nat) (bound : n ≤ f.callCount) : (fieldCallsRun f s n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin f.callCount := ⟨n, by omega⟩
    let mid := fieldCallsRun f s n
    let call := f.callAt n
    have rsp : mid.reg 2#5 = s.reg 2#5 := schedule.keeps n (by omega) _ (.inl rfl)
    have dst : call.destination.address mid = call.destination.address s := by
      have kept : fieldKeeps call.destination.base := by cases call.destination <;> simp [DataArg.base, fieldKeeps]
      rw [DataArg.address, DataArg.address, schedule.keeps n (by omega) _ kept]
    exact ((schedule.steps i).untouched p (by rw [dst]; exact output i) (fun _ => by rw [rsp]; exact nested)).trans
      (ih (by omega))

private theorem body_outside (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) (p : Addr)
    (away : PointBodyProtected f s p) : (pointWorked f s).mem.cells p = (pointSaved f s).mem.cells p :=
  (pointFieldPrefix_outside f _ s.pc p (pointCallSchedule f s.pc _ inv.aligned inv.startPC) away.destination
    away.multiplication f.callCount (by omega)).trans (operands_outside f s inv p away.toPointOperandProtected)

structure PointCoreSaved (f : PointOperation) (s : CPU) : Prop where
  returnEven : (s.reg 1#5).toNat % 2 = 0
  saved : ∀ (i : Fin 13) (j : Fin 8), PointBodyProtected f s (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem callerWords (f : PointOperation) (s : CPU) (inv : PointCoreInput f s)
    (frame : PointCoreSaved f s) (i : Fin 13) :
    (pointWorked f s).mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register := by
  have stored : (pointSaved f s).mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register := by
    rw [(pointSaves f s).2]
    exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
  rw [← stored]
  apply read64_eq_of_cells
  intro j
  exact body_outside f s inv _ (frame.saved i j)

private theorem restore_view (f : PointOperation) (s : CPU) :
    let out := execute f.returnCode s
    out.reg 2#5 = s.reg 2#5 + BitVec.ofNat 64 (f.locals + 112) ∧
    out.pc = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 f.locals) &&& ~~~(1#64) ∧
    out.mem = s.mem ∧
    ∀ slot ∈ frameSlots, out.reg slot.register = s.mem.read64 (frameSlotAddress f.locals s slot) := by
  cases f
  · exact wideLeave_effect s 576
  · exact ⟨caller_return_stack 384 s, caller_return_pc 384 s, caller_return_memory 384 s,
      caller_return_slot 384 s⟩

theorem pointCore_outside (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) (p : Addr)
    (away : PointBodyProtected f s p) (save : 104 ≤ (p - savedBase s).toNat) :
    (pointReturned f s).mem.cells p = s.mem.cells p := by
  have memory : (pointReturned f s).mem = (pointWorked f s).mem :=
    (restore_view f (pointWorked f s)).2.2.1
  rw [memory, body_outside f s inv p away, (pointSaves f s).2]
  exact writeWords_outside _ _ _ 13 p save

structure PointCoreABI (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  regs : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointCore_abi (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) (frame : PointCoreSaved f s) :
    PointCoreABI s (pointReturned f s) := by
  let w := pointWorked f s
  have view := restore_view f w
  have sp : w.reg 2#5 = reservedStack s f.locals :=
    ((pointCallSchedule f s.pc _ inv.aligned inv.startPC).keeps f.callCount (by omega) _ (.inl rfl)).trans
      (capture_stack f s inv)
  have top : reservedStack s f.locals + BitVec.ofNat 64 f.locals = savedBase s := by
    unfold reservedStack savedBase
    rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have slotIds : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  have link : w.mem.read64 (savedBase s) = s.reg 1#5 := by
    simpa [wordOffset] using callerWords f s inv frame ⟨0, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [pointReturned, view.1, sp, reservedStack, BitVec.sub_add_cancel]
  · rw [pointReturned, view.2.1, sp, top, link]
    exact align_link _ frame.returnEven
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by rw [slotIds]; exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [pointReturned, view.2.2.2 _ member, frameSlotAddress, savedOffset, frameSlot_index i, sp,
      BitVec.ofNat_add, ← BitVec.add_assoc, top]
    exact callerWords f s inv frame i

end Crypto.Ed25519.PublicKey.RISCV64
