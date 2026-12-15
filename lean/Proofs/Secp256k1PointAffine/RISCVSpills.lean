import Proofs.Poly1305.RISCV64Linked
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.Secp256k1.PointAffine.RISCV64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.RISCV64 (Op scalar execute)
open Crypto.Poly1305.RISCV64 (execute_append)

open Crypto.RISCV64 (CPU Reg reg_advance reg_put reg_write memory_put memory_advance)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

/-- The secp256k1 frame spills the first seven RV64 slots. -/
def frameSlots := Crypto.HMACSHA256.RISCV64.frameSlots.take 7

def savedOffset (localBytes : Nat) (slot : FrameSlot) : Word :=
  BitVec.ofNat 64 (localBytes + 8 * slot.index)

def frameSlotAddress (localBytes : Nat) (s : CPU) (slot : FrameSlot) : Word :=
  s.reg 2#5 + savedOffset localBytes slot

def callerEnter (localBytes : Nat) : List Op :=
  scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (localBytes + 64))) 2 ::
    frameSlots.map (fun slot => scalar (.store .double slot.register 2#5 (savedOffset localBytes slot)) 2)

def callerLeave (localBytes : Nat) : List Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset localBytes slot)) 2) ++
    [scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (localBytes + 64))) 2, scalar .ret 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
def reservedStack (s : CPU) (localBytes : Nat) : Word := s.reg 2#5 - BitVec.ofNat 64 (localBytes + 64)
def savedBase (s : CPU) : Word := s.reg 2#5 - 64#64

private theorem execute_cons (op : Op) (tail : List Op) (s : CPU) :
    execute (op :: tail) s = execute tail (op.step s) := rfl

private theorem execute_nil (s : CPU) : execute [] s = s := rfl

private def spillSlot (localBytes : Nat) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance 2).write (s.mem.write64 (frameSlotAddress localBytes s slot) (s.reg slot.register))

private theorem spill_fold (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.store .double slot.register 2#5 (savedOffset localBytes slot)) 2)) s =
      slots.foldl (spillSlot localBytes) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => exact ih (spillSlot localBytes s slot)

private theorem spill_regs (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    (slots.foldl (spillSlot localBytes) s).regs = s.regs := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (tail.foldl (spillSlot localBytes) (spillSlot localBytes s slot)).regs = _
    rw [ih]
    rfl

private theorem spill_pc (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    (slots.foldl (spillSlot localBytes) s).pc = s.pc + BitVec.ofNat 64 (2 * slots.length) := by
  induction slots generalizing s with
  | nil => simp
  | cons slot tail ih =>
    rw [List.foldl_cons, ih]
    change s.pc + 2#64 + BitVec.ofNat 64 (2 * tail.length) = _
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm 2#64]

private theorem spill_memory (localBytes : Nat) (s : CPU) (n : Nat) (limit : n ≤ 13) :
    (((List.range n).map frameSlot).foldl (spillSlot localBytes) s).mem =
      writeWords s.mem (s.reg 2#5 + BitVec.ofNat 64 localBytes) (fun i => s.reg (frameSlot i).register) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    let mid := ((List.range n).map frameSlot).foldl (spillSlot localBytes) s
    change (spillSlot localBytes mid (frameSlot n)).mem = _
    have reg (r : Reg) : mid.reg r = s.reg r := by simp only [Crypto.RISCV64.CPU.reg, mid, spill_regs]
    simp only [spillSlot, Crypto.RISCV64.memory_write, frameSlotAddress, savedOffset,
      frameSlot_index ⟨n, by omega⟩, reg, mid, ih (by omega), writeWords, BitVec.ofNat_add, BitVec.add_assoc]

private theorem saved_base (s : CPU) (localBytes : Nat) :
    reservedStack s localBytes + BitVec.ofNat 64 localBytes = savedBase s := by
  rw [reservedStack, savedBase, Nat.add_comm, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem caller_enter_execution (s : CPU) (localBytes : Nat) :
    let out := execute (callerEnter localBytes) s
    out.regs = (s.put 2#5 (reservedStack s localBytes)).regs ∧ out.pc = s.pc + 16#64 ∧
      out.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 7 := by
  let reserved := (s.advance 2).put 2#5 (reservedStack s localBytes)
  have entry : (scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (localBytes + 64))) 2).step s = reserved := by
    simp [reserved, reservedStack, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg]
  have code : execute (callerEnter localBytes) s = frameSlots.foldl (spillSlot localBytes) reserved := by
    rw [callerEnter, execute_cons, entry, spill_fold]
  have sp : reserved.reg 2#5 = reservedStack s localBytes := by simp [reserved]
  change (execute (callerEnter localBytes) s).regs = _ ∧
    (execute (callerEnter localBytes) s).pc = _ ∧ (execute (callerEnter localBytes) s).mem = _
  rw [code, spill_regs, spill_pc]
  refine ⟨rfl, ?_, ?_⟩
  · change s.pc + 2#64 + 14#64 = _
    rw [BitVec.add_assoc]
    rfl
  · have registers : ∀ i : Fin 13, (frameSlot i.val).register ≠ 2#5 := by decide +kernel
    have slots : frameSlots = (List.range 7).map frameSlot := by decide +kernel
    have all (i : Nat) : reserved.reg (frameSlot i).register = s.reg (frameSlot i).register := by
      have inside (hi : i < 13) : reserved.reg (frameSlot i).register = s.reg (frameSlot i).register := by
        simp only [reserved, reg_put, if_neg (registers ⟨i, hi⟩), reg_advance]
        split
        · rename_i zero
          rw [zero, Crypto.RISCV64.reg_zero]
        · rfl
      by_cases hi : i < 13
      · exact inside hi
      · have none : Crypto.HMACSHA256.RISCV64.frameSlots[i]? = none := List.getElem?_eq_none (by
          have len : Crypto.HMACSHA256.RISCV64.frameSlots.length = 13 := by decide
          omega)
        change reserved.reg (Crypto.HMACSHA256.RISCV64.frameSlots[i]?.getD ⟨i, 0⟩).register = s.reg (Crypto.HMACSHA256.RISCV64.frameSlots[i]?.getD ⟨i, 0⟩).register
        rw [none]
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    rw [slots, spill_memory _ _ _ (by decide), sp, saved_base, funext all]
    rfl

theorem caller_enter_saved (s : CPU) (localBytes : Nat) (i : Fin 7) :
    (execute (callerEnter localBytes) s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  rw [(caller_enter_execution s localBytes).2.2]
  exact writeWords_word _ _ _ 7 i.val i.isLt (by decide)

def reloadSlot (localBytes : Nat) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance 2).put slot.register (s.mem.read64 (frameSlotAddress localBytes s slot))

def reloadedFrame (localBytes : Nat) (s : CPU) : CPU := frameSlots.foldl (reloadSlot localBytes) s

private theorem reload_fold (localBytes : Nat) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset localBytes slot)) 2)) s =
      slots.foldl (reloadSlot localBytes) s := by
  induction slots generalizing s with
  | nil => rw [List.map_nil, execute_nil]; rfl
  | cons slot tail ih =>
    rw [List.map_cons, execute_cons, List.foldl_cons]
    exact ih (reloadSlot localBytes s slot)

theorem caller_leave_execution (s : CPU) (localBytes : Nat) :
    let frame := reloadedFrame localBytes s
    execute (callerLeave localBytes) s =
      { (frame.advance 2).put 2#5 (frame.reg 2#5 + BitVec.ofNat 64 (localBytes + 64)) with
        pc := frame.reg 1#5 &&& ~~~(1#64) } := by
  rw [callerLeave, execute_append, reload_fold]
  change execute [_, _] (reloadedFrame localBytes s) = _
  generalize reloadedFrame localBytes s = frame
  simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put]

private theorem reload_keeps (locals : Nat) (slots : List FrameSlot) (s : CPU) (r : Reg)
    (untouched : ∀ slot ∈ slots, slot.register ≠ r) :
    (slots.foldl (reloadSlot locals) s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldl_cons, ih _ (fun q h => untouched q (List.mem_cons_of_mem _ h)),
      reloadSlot, reg_put, if_neg (Ne.symm (untouched _ List.mem_cons_self)), reg_advance]
    split
    · rename_i clear
      rw [clear, Crypto.RISCV64.reg_zero]
    · rfl

theorem frame_slot_registers : ∀ slot ∈ frameSlots, slot.register ≠ 0 ∧ slot.register ≠ 2#5 := by
  decide +kernel

theorem reloaded_stack (locals : Nat) (s : CPU) :
    (reloadedFrame locals s).reg 2#5 = s.reg 2#5 :=
  reload_keeps locals frameSlots s _ (fun slot h => (frame_slot_registers slot h).2)

theorem reloaded_memory (locals : Nat) (s : CPU) :
    (reloadedFrame locals s).mem = s.mem := by
  have keep (slots : List FrameSlot) (t : CPU) : (slots.foldl (reloadSlot locals) t).mem = t.mem := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot rest ih => rw [List.foldl_cons, ih, reloadSlot, memory_put, memory_advance]
  exact keep frameSlots s

theorem reloaded_slot (locals : Nat) (s : CPU) (slot : FrameSlot) (inFrame : slot ∈ frameSlots) :
    (reloadedFrame locals s).reg slot.register = s.mem.read64 (frameSlotAddress locals s slot) := by
  have load (slots : List FrameSlot) (t : CPU) (inside : slot ∈ slots)
      (unique : (slots.map FrameSlot.register).Nodup)
      (valid : ∀ q ∈ slots, q.register ≠ 0 ∧ q.register ≠ 2#5) :
      (slots.foldl (reloadSlot locals) t).reg slot.register = t.mem.read64 (frameSlotAddress locals t slot) := by
    induction slots generalizing t with
    | nil => simp at inside
    | cons head tail ih =>
      have headOK := valid head List.mem_cons_self
      have tailOK (q : FrameSlot) (h : q ∈ tail) := valid q (List.mem_cons_of_mem _ h)
      rw [List.map_cons, List.nodup_cons] at unique
      rw [List.foldl_cons]
      rcases List.mem_cons.mp inside with same | remaining
      · subst head
        rw [reload_keeps _ _ _ _ (fun q h eq => unique.1 (List.mem_map.mpr ⟨q, h, eq⟩)),
          reloadSlot, reg_put, if_neg headOK.1, if_pos rfl]
      · rw [ih _ remaining unique.2 tailOK, reloadSlot, memory_put, memory_advance, frameSlotAddress,
          reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (Ne.symm headOK.2), reg_advance]
        rfl
  exact load frameSlots s inFrame (by decide +kernel) frame_slot_registers

attribute [local irreducible] reloadedFrame
set_option maxHeartbeats 2750000
set_option maxRecDepth 8192

theorem caller_return_slot (locals : Nat) (s : CPU) (slot : FrameSlot) (inFrame : slot ∈ frameSlots) :
    (execute (callerLeave locals) s).reg slot.register = s.mem.read64 (frameSlotAddress locals s slot) := by
  rw [caller_leave_execution]
  change ((reloadedFrame locals s).advance 2 |>.put 2#5 _).reg slot.register = _
  rw [reg_put, if_neg (frame_slot_registers slot inFrame).1, if_neg (frame_slot_registers slot inFrame).2,
    reg_advance, reloaded_slot _ _ _ inFrame]

theorem caller_return_stack (locals : Nat) (s : CPU) :
    (execute (callerLeave locals) s).reg 2#5 = s.reg 2#5 + BitVec.ofNat 64 (locals + 64) := by
  rw [caller_leave_execution]
  change ((reloadedFrame locals s).advance 2 |>.put 2#5 _).reg 2#5 = _
  rw [reg_put, reloaded_stack, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl]

theorem caller_return_pc (locals : Nat) (s : CPU) :
    (execute (callerLeave locals) s).pc = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 locals) &&& ~~~(1#64) := by
  rw [caller_leave_execution]
  let link : FrameSlot := ⟨0, 1#5⟩
  have saved := reloaded_slot locals s link (by decide +kernel)
  change (reloadedFrame locals s).reg 1#5 &&& ~~~(1#64) = _
  rw [saved]
  rfl

theorem caller_return_memory (locals : Nat) (s : CPU) :
    (execute (callerLeave locals) s).mem = s.mem := by
  rw [caller_leave_execution]
  change ((reloadedFrame locals s).advance 2 |>.put 2#5
    ((reloadedFrame locals s).reg 2#5 + BitVec.ofNat 64 (locals + 64))).mem = s.mem
  rw [memory_put, memory_advance, reloaded_memory]

theorem caller_untouched (locals : Nat) (s : CPU) (r : Reg) (nz : r ≠ 0) (sp : r ≠ 2#5)
    (outside : ∀ slot ∈ frameSlots, slot.register ≠ r) :
    (execute (callerLeave locals) s).reg r = s.reg r := by
  rw [caller_leave_execution]
  change ((reloadedFrame locals s).advance 2 |>.put 2#5 _).reg r = _
  rw [reg_put, if_neg nz, if_neg sp, reg_advance]
  unfold reloadedFrame
  exact reload_keeps locals frameSlots s r outside

end Crypto.Secp256k1.PointAffine.RISCV64
