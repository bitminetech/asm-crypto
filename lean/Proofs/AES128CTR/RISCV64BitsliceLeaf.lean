import Proofs.AES128CTR.RISCV64BitsliceCore
import Proofs.ARM64.ImportedHashInitFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (region_store_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)

private def scalar (op : Crypto.RISCV64.Op) : Op := .core (Crypto.Poly1305.RISCV64.scalar op 2)

def leafEnterCode : List Op :=
  [scalar (.addi 2 2 (-16#64)), scalar (.store .double 8 2 0), scalar (.store .double 9 2 8)]

def leafLeaveCode : List Op :=
  [scalar (.load .double 8 2 0), scalar (.load .double 9 2 8), scalar (.addi 2 2 16), scalar .ret]

theorem leaf_frame_bound :
    (bitsliceInstructions.take 3).mapM decodeChunk = some leafEnterCode ∧
    (bitsliceInstructions.drop 337).mapM decodeChunk = some leafLeaveCode := by
  decide +kernel

def leafStack (s : CPU) : BitVec 64 := s.reg 2#5 - 16#64
def savedWord (s : CPU) (i : Nat) : BitVec 64 := if i = 0 then s.reg 8#5 else s.reg 9#5
def leafMemory (s : CPU) : Crypto.RISCV64.Memory := Crypto.HMACSHA256.ARM64.writeWords s.mem (leafStack s) (savedWord s) 2

private theorem enter_instructions (s : CPU) :
    runDecoded leafEnterCode s =
      let a := (s.advance 2).put 2#5 (s.reg 2#5 + (-16#64))
      let b := (a.advance 2).write (a.mem.write64 (a.reg 2#5 + 0#64) (a.reg 8#5))
      (b.advance 2).write (b.mem.write64 (b.reg 2#5 + 8#64) (b.reg 9#5)) := rfl

private theorem leaf_memory_eq (s : CPU) :
    (s.mem.write64 (leafStack s) (s.reg 8#5)).write64 (leafStack s + 8#64) (s.reg 9#5) = leafMemory s := by
  simp only [leafMemory, Crypto.HMACSHA256.ARM64.writeWords, savedWord, if_true, if_false,
    show (1 : Nat) ≠ 0 by decide, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

set_option maxRecDepth 4096 in
theorem leaf_enter_effect (s : CPU) :
    let out := runDecoded leafEnterCode s
    out.mem = leafMemory s ∧ out.pc = s.pc + 6#64 ∧ out.reg 2#5 = leafStack s ∧
      out.reg 1#5 = s.reg 1#5 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 := by
  dsimp only
  rw [enter_instructions]
  simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.reg_write, Crypto.RISCV64.pc_write,
    Crypto.RISCV64.memory_write, ← BitVec.sub_eq_add_neg, leafStack,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, if_true, if_false, and_self]
  exact ⟨leaf_memory_eq s, trivial⟩

set_option maxRecDepth 4096 in
theorem leaf_leave_effect (s : CPU) :
    let out := runDecoded leafLeaveCode s
    out.mem = s.mem ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧ out.reg 2#5 = s.reg 2#5 + 16#64 ∧
      out.reg 8#5 = s.mem.read64 (s.reg 2#5) ∧ out.reg 9#5 = s.mem.read64 (s.reg 2#5 + 8#64) := by
  simp (config := {decide := true}) [leafLeaveCode, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]

private theorem lane_stores_outside (m : Crypto.RISCV64.Memory) (base : BitVec 64) (words : Words)
    (indices : List (Fin 8)) (p : BitVec 64) (outside : 64 ≤ (p - base).toNat) :
    (writeLanes m base words indices).cells p = m.cells p := by
  induction indices generalizing m with
  | nil => rfl
  | cons i tail ih =>
    have apart : 8 ≤ (p - (base + BitVec.ofNat 64 (8 * i.val))).toNat :=
      region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
    exact (ih _).trans (write64_cells_outside _ _ _ _ apart)

structure BitsliceLeafSeparation (s : CPU) : Prop where
  inputOutsideFrame : ∀ (i j : Fin 8), 16 ≤ ((laneAddress s i + BitVec.ofNat 64 j.val) - leafStack s).toNat
  directionOutsideFrame : ∀ j : Fin 8, 16 ≤ ((s.reg 11#5 + BitVec.ofNat 64 j.val) - leafStack s).toNat
  frameOutsideOutput : ∀ (i : Fin 2) (j : Fin 8), 64 ≤
    ((leafStack s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - s.reg 10#5).toNat

def executeBitslice (s : CPU) : CPU := runDecoded leafLeaveCode (executeBitsliceCore (runDecoded leafEnterCode s))

theorem bitslice_entered_direction (s : CPU) (separate : BitsliceLeafSeparation s) :
    let entered := runDecoded leafEnterCode s
    entered.mem.read64 (entered.reg 11#5) = s.mem.read64 (s.reg 11#5) := by
  obtain ⟨memory, _, _, _, _, mode⟩ := leaf_enter_effect s
  dsimp only
  rw [mode, memory]
  apply read64_eq_of_cells
  intro i
  exact writeWords_outside _ _ _ _ _ (separate.directionOutsideFrame i)

theorem bitslice_leaf_effect (s : CPU) (separate : BitsliceLeafSeparation s) :
    let input := fun i : Fin 8 => s.mem.read64 (laneAddress s i)
    let packed := if s.mem.read64 (s.reg 11#5) = 0#64 then bitslice input else unbitslice input
    let out := executeBitslice s
    out.mem = writeLanes (leafMemory s) (s.reg 10#5) packed (List.finRange 8) ∧
      out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 := by
  let entered := runDecoded leafEnterCode s
  let ready := executeBitsliceCore entered
  let out := runDecoded leafLeaveCode ready
  obtain ⟨enterMem, _, sp, link, args, mode⟩ := leaf_enter_effect s
  obtain ⟨coreMem, coreSP, coreLR, _, _⟩ := bitslice_core_effect entered
  obtain ⟨memory, returnPC, returnSP, saved0, saved1⟩ := leaf_leave_effect ready
  have input : (fun i : Fin 8 => entered.mem.read64 (laneAddress entered i)) = fun i : Fin 8 => s.mem.read64 (laneAddress s i) := by
    funext i
    have addr : laneAddress entered i = laneAddress s i := by unfold laneAddress; rw [args]
    rw [addr, enterMem]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (separate.inputOutsideFrame i j))
  have direction : entered.mem.read64 (entered.reg 11#5) = s.mem.read64 (s.reg 11#5) := by
    rw [mode, enterMem]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (separate.directionOutsideFrame j))
  have coreStack : ready.reg 2#5 = leafStack s := coreSP.trans sp
  have values (i : Fin 2) : ready.mem.read64 (leafStack s + BitVec.ofNat 64 (8 * i.val)) = savedWord s i.val := by
    rw [coreMem, args, direction, input, enterMem]
    have same : (writeLanes (leafMemory s) (s.reg 10#5)
        (if s.mem.read64 (s.reg 11#5) = 0#64 then bitslice (fun j => s.mem.read64 (laneAddress s j)) else
          unbitslice (fun j => s.mem.read64 (laneAddress s j))) (List.finRange 8)).read64
        (leafStack s + BitVec.ofNat 64 (8 * i.val)) = (leafMemory s).read64 (leafStack s + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => lane_stores_outside _ _ _ _ _ (separate.frameOutsideOutput i j))
    exact same.trans (writeWords_word _ _ _ _ _ i.isLt (by decide))
  refine ⟨?_, returnPC.trans (congrArg (· &&& 0xfffffffffffffffe#64) (coreLR.trans link)), ?_, ?_, ?_⟩
  · change out.mem = _
    rw [memory, coreMem, args, direction, input, enterMem]
  · change out.reg 2#5 = _
    rw [returnSP, coreStack, leafStack, BitVec.sub_add_cancel]
  · change out.reg 8#5 = _
    rw [saved0, coreStack]
    have same := values 0
    change ready.mem.read64 (leafStack s + 0#64) = s.reg 8#5 at same
    simpa only [BitVec.add_zero] using same
  · change out.reg 9#5 = _
    rw [saved1, coreStack]
    exact values 1

end Crypto.AES128CTR.RISCV64
