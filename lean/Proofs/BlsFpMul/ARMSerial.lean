import Proofs.BlsFpMul.ARMBody
import Proofs.BlsFpMul.ARMStack

namespace Crypto.BlsFpMul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside read64_eq_of_cells writeWords_word)

def tableAddress (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 arm64ModulusOffset

def frameAddress (s : Arm64.State) : Word := s.sp - 32#64

def apart (a : Word) (size : Nat) (b : Word) (width : Nat) : Prop :=
  ∀ i : Nat, i < width → size ≤ (b + BitVec.ofNat 64 i - a).toNat

structure Operands (s : Arm64.State) : Prop where
  leftRead : TableReads s.mem (s.readReg64 .x1)
  rightRead : digitReads s offsets
  rightReduced : (tableInput s.mem (s.readReg64 .x2)).value < modulus
  tableRead : TableReads s.mem (tableAddress s)
  inverseRead : s.mem.canRead (tableAddress s + 48#64) 8 = true
  inverse : s.mem.read64 (tableAddress s + 48#64) = BitVec.ofNat 64 negInverse
  table : tableInput s.mem (tableAddress s) = modulusWords
  outputWrite : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  stackAligned : frameAddress s &&& 15#64 = 0#64
  stackReadable : ∀ i : Fin 4, s.mem.canRead (frameAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWritable : ∀ i : Fin 4, s.mem.canWrite (frameAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackLeft : apart (frameAddress s) 32 (s.readReg64 .x1) 48
  stackRight : apart (frameAddress s) 32 (s.readReg64 .x2) 48
  stackTable : apart (frameAddress s) 32 (tableAddress s) 56
  outputStack : apart (s.readReg64 .x0) 48 (frameAddress s) 32

private theorem add_offset (word : Word) (a b : Nat) :
    word + BitVec.ofNat 64 a + BitVec.ofNat 64 b = word + BitVec.ofNat 64 (a + b) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem frame_word (s : Arm64.State) (base : Word) (width off : Nat)
    (disjoint : apart (frameAddress s) 32 base width) (bounded : off + 8 ≤ width) :
    (frameMemory s).read64 (base + BitVec.ofNat 64 off) =
      s.mem.read64 (base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply writeWords_outside
  rw [add_offset]
  exact disjoint _ (by have := i.isLt; omega)

private theorem frame_table (s : Arm64.State) (base : Word) (width : Nat)
    (disjoint : apart (frameAddress s) 32 base width) (bounded : 48 ≤ width) :
    tableInput (frameMemory s) base = tableInput s.mem base := by
  have h0 := frame_word s base width 0 disjoint (by omega)
  have h1 := frame_word s base width 8 disjoint (by omega)
  have h2 := frame_word s base width 16 disjoint (by omega)
  have h3 := frame_word s base width 24 disjoint (by omega)
  have h4 := frame_word s base width 32 disjoint (by omega)
  have h5 := frame_word s base width 40 disjoint (by omega)
  simp only [BitVec.add_zero] at h0
  unfold tableInput Crypto.BlsFpNeg.ARM64.readWords
  simp only [Words.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem frame_read (s : Arm64.State) (base : Word) (readable : TableReads s.mem base) :
    TableReads (frameMemory s) base :=
  ⟨writeWords_canRead _ _ _ _ _ _ readable.first,
   writeWords_canRead _ _ _ _ _ _ readable.second,
   writeWords_canRead _ _ _ _ _ _ readable.third,
   writeWords_canRead _ _ _ _ _ _ readable.fourth,
   writeWords_canRead _ _ _ _ _ _ readable.fifth,
   writeWords_canRead _ _ _ _ _ _ readable.sixth⟩

private theorem entered_table (s : Arm64.State) :
    (entered s).pc + BitVec.ofNat 64 (arm64ModulusOffset - 12) = tableAddress s := by
  change s.pc + 12#64 + BitVec.ofNat 64 (arm64ModulusOffset - 12) = _
  rw [BitVec.add_assoc]
  rfl

private theorem entered_reg (s : Arm64.State) (r : BitVec 5) :
    (entered s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [entered, Arm64.State.readReg64, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.writeReg64]

private theorem save_read (s : Arm64.State) (result : Words) (apart' : apart (s.readReg64 .x0) 48 (frameAddress s) 32)
    (i : Fin 4) :
    (Crypto.BlsFpNeg.ARM64.writeWords (frameMemory s) (s.readReg64 .x0) result).read64
        (frameAddress s + BitVec.ofNat 64 (8 * i.val)) = saveWord s i.val := by
  rw [← writeWords_word s.mem (frameAddress s) (saveWord s) 4 i.val i.isLt (by decide)]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [add_offset]
  exact apart' _ (by have := i.isLt; have := j.isLt; omega)

private theorem restored_saved (mid initial : Arm64.State)
    (stack : mid.sp = frameAddress initial)
    (saved : ∀ i : Fin 4, mid.mem.read64 (frameAddress initial + BitVec.ofNat 64 (8 * i.val)) =
      saveWord initial i.val) :
    (restored mid).readReg64 .x19 = initial.readReg64 .x19 ∧
    (restored mid).readReg64 .x20 = initial.readReg64 .x20 ∧
    (restored mid).readReg64 .x21 = initial.readReg64 .x21 ∧
    (restored mid).readReg64 .x22 = initial.readReg64 .x22 := by
  have h0 := saved 0
  have h1 := saved 1
  have h2 := saved 2
  have h3 := saved 3
  simp (config := {decide := true}) [restored, stack, Arm64.State.setPC, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    Arm64.RegFile.read, Arm64.RegFile.write, saveWord] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

attribute [local irreducible] runDecoded

set_option maxHeartbeats 6000000 in
theorem serial (s : Arm64.State) (o : Operands s) :
    let out := runDecoded code s
    ∃ result : Words,
      result.value = referenceValue (tableInput s.mem (s.readReg64 .x1)).value
        (tableInput s.mem (s.readReg64 .x2)).value ∧
      out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory s) (s.readReg64 .x0) result ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 := by
  let enteredState := entered s
  let mid := runDecoded body enteredState
  have left := frame_table s (s.readReg64 .x1) 48 o.stackLeft (by decide)
  have right := frame_table s (s.readReg64 .x2) 48 o.stackRight (by decide)
  have constants := frame_table s (tableAddress s) 56 o.stackTable (by decide)
  have inv := frame_word s (tableAddress s) 56 48 o.stackTable (by decide)
  have leftReg : enteredState.readReg64 .x1 = s.readReg64 .x1 := entered_reg s 1#5
  have rightReg : enteredState.readReg64 .x2 = s.readReg64 .x2 := entered_reg s 2#5
  have targetReg : enteredState.readReg64 .x0 = s.readReg64 .x0 := entered_reg s 0#5
  have linkReg : enteredState.readReg64 .lr = s.readReg64 .lr := entered_reg s 30#5
  have mem : enteredState.mem = frameMemory s := rfl
  obtain ⟨answer, value, output, link, stack, status⟩ := body_serial enteredState
    (by rw [mem, leftReg]; exact frame_read _ _ o.leftRead)
    (by intro offset member; rw [mem, rightReg]; exact writeWords_canRead _ _ _ _ _ _ (o.rightRead offset member))
    (by rw [mem, rightReg, right]; exact o.rightReduced)
    (by rw [entered_table, mem]; exact frame_read _ _ o.tableRead)
    (by rw [entered_table, mem]; exact writeWords_canRead _ _ _ _ _ _ o.inverseRead)
    (by rw [entered_table, mem]; exact (inv.trans o.inverse))
    (by rw [entered_table, mem, constants]; exact o.table)
    (by intro i; rw [mem, targetReg]; simpa [frameMemory] using o.outputWrite i)
  rw [mem, leftReg, rightReg, left, right] at value
  rw [mem, targetReg] at output
  have stackAddress : mid.sp = frameAddress s := stack
  have canRead : ∀ i : Fin 4, mid.mem.canRead (mid.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [output, stackAddress]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (o.stackReadable i))
  have leave := leave_effect mid (stackAddress ▸ o.stackAligned) canRead
  have removed (i : Fin 4) := save_read s answer o.outputStack i
  have restoredRegs := restored_saved mid s stackAddress (by intro i; rw [output]; exact removed i)
  simp only [code_parts, run_append, enter_effect s o.stackAligned o.stackWritable]
  change ∃ result, _ ∧ (runDecoded leaveFrame mid).mem = _ ∧ _
  rw [leave]
  refine ⟨answer, value, output, link.trans linkReg, ?_, status, restoredRegs⟩
  change mid.sp + 32#64 = s.sp
  rw [stackAddress, frameAddress, BitVec.sub_add_cancel]

end Crypto.BlsFpMul.ARM64
