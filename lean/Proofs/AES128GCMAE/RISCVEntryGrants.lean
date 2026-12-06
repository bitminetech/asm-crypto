import Proofs.AES128GCMAE.RISCVResources

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants data_grants_append)
open Crypto.Poly1305.RISCV64 (savedOffset frameSlotAddress frame_slot_registers)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)
private def saveOp (slot : FrameSlot) : Op := scalar (.store .double slot.register 2#5 (savedOffset 816 slot)) 4
private def loadOp (slot : FrameSlot) : Op := scalar (.load .double slot.register 2#5 (savedOffset 816 slot)) 4
private def reserve : Op := scalar (.addi 2 2 (-928#64)) 4
private def release : Op := scalar (.addi 2 2 928#64) 4

theorem wrapper_enter_operations : wrapperEnterCode.map Op.core = reserve :: frameSlots.map saveOp := by decide +kernel
theorem wrapper_leave_operations : wrapperLeaveCode.map Op.core = frameSlots.map loadOp ++ [release, scalar .ret 2] := by
  decide +kernel

private theorem save_data (s : CPU) (slots : List FrameSlot)
    (rights : ∀ slot ∈ slots, (Access.write (frameSlotAddress 816 s slot) .double).permitted s.mem = true) :
    DataGrants (slots.map saveOp) s := by
  induction slots generalizing s with
  | nil => exact True.intro
  | cons slot tail ih =>
    let out := (saveOp slot).step s
    have sp : out.reg 2#5 = s.reg 2#5 := rfl
    have tailRights (q : FrameSlot) (h : q ∈ tail) :
        (Access.write (frameSlotAddress 816 out q) .double).permitted out.mem = true := by
      unfold frameSlotAddress
      rw [sp]
      exact (saveOp slot).permitted_after s _ (rights q (List.mem_cons_of_mem _ h))
    have first : (saveOp slot).accesses s = [.fetch s.pc 4, .write (frameSlotAddress 816 s slot) .double] := rfl
    simp only [List.map_cons, DataGrants, first, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil, Bool.and_true]
    exact ⟨rights slot List.mem_cons_self, ih out tailRights⟩

private theorem load_data (s : CPU) (slots : List FrameSlot) (members : ∀ q ∈ slots, q ∈ frameSlots)
    (rights : ∀ slot ∈ slots, (Access.read (frameSlotAddress 816 s slot) .double).permitted s.mem = true) :
    DataGrants (slots.map loadOp) s := by
  induction slots generalizing s with
  | nil => exact True.intro
  | cons slot tail ih =>
    let out := (loadOp slot).step s
    have reg := (frame_slot_registers slot (members slot List.mem_cons_self)).2
    have sp : out.reg 2#5 = s.reg 2#5 := by
      change ((s.advance 4).put slot.register _).reg 2#5 = _
      rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 0), if_neg reg.symm, Crypto.RISCV64.reg_advance]
    have tailRights (q : FrameSlot) (h : q ∈ tail) :
        (Access.read (frameSlotAddress 816 out q) .double).permitted out.mem = true := by
      unfold frameSlotAddress
      rw [sp]
      exact (loadOp slot).permitted_after s _ (rights q (List.mem_cons_of_mem _ h))
    have first : (loadOp slot).accesses s = [.fetch s.pc 4, .read (frameSlotAddress 816 s slot) .double] := rfl
    simp only [List.map_cons, DataGrants, first, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil, Bool.and_true]
    exact ⟨rights slot List.mem_cons_self, ih out (fun q h => members q (List.mem_cons_of_mem _ h)) tailRights⟩

theorem wrapper_enter_data (s : CPU)
    (rights : ∀ slot ∈ frameSlots, (Access.write (wrapperStack s + savedOffset 816 slot) .double).permitted s.mem = true) :
    DataGrants (wrapperEnterCode.map Op.core) s := by
  rw [wrapper_enter_operations]
  change true = true ∧ DataGrants _ (reserve.step s)
  refine ⟨rfl, save_data _ _ ?_⟩
  intro slot member
  have stack : (reserve.step s).reg 2#5 = wrapperStack s := by
    change ((s.advance 4).put 2#5 (s.reg 2#5 + (-928#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 0), if_pos rfl]
    unfold wrapperStack Crypto.Poly1305.RISCV64.reservedStack
    rw [BitVec.sub_eq_add_neg]
  unfold frameSlotAddress
  rw [stack]
  exact rights slot member

theorem wrapper_leave_data (s : CPU)
    (rights : ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 816 s slot) .double).permitted s.mem = true) :
    DataGrants (wrapperLeaveCode.map Op.core) s := by
  rw [wrapper_leave_operations, data_grants_append]
  exact ⟨load_data s _ (fun _ member => member) rights, ⟨rfl, rfl, True.intro⟩⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem wrapper_read_data (s : CPU)
    (count : (Access.read (s.reg 12#5 + 16#64) .double).permitted s.mem = true)
    (capacity : (Access.read (s.reg 14#5) .double).permitted s.mem = true) :
    DataGrants wrapperReadCode s := by
  change DataGrants
    [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 19 0 12) 2, scalar (.add 20 0 13) 2,
      scalar (.add 21 0 14) 2, scalar (.addi 10 0 1) 2, scalar (.load .double 22 19 16) 4,
      scalar (.load .double 5 21 0) 4, scalar (.addi 6 0 40) 4] s
  simp (config := {decide := true}) [scalar, DataGrants, Op.step, Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.Width.load, show s.reg 0#5 = 0#64 from rfl,
    count, capacity]

set_option maxRecDepth 10000 in
theorem wrapper_capacity_data (s : CPU) : DataGrants [checkCapacity] s := ⟨rfl, True.intro⟩
theorem wrapper_count_data (s : CPU) : DataGrants [subtractHeader, checkCount] s := ⟨rfl, rfl, True.intro⟩

end Crypto.AES128GCMAE.RISCV64
