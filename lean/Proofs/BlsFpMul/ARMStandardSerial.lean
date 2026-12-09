import Proofs.BlsFpMul.ARMStandardFrame
import Proofs.BlsFpMul.ARMSerial

namespace Crypto.BlsFpMul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside read64_eq_of_cells writeWords_word)

def stagedTableAddress (s : Arm64.State) : Word := s.pc + BitVec.ofNat 64 Standard.arm64ModulusOffset

structure StagedOperands (s : Arm64.State) : Prop where
  leftRead : TableReads s.mem (s.readReg64 .x0)
  rightRead : ∀ off ∈ offsets, s.mem.canRead (s.readReg64 .x1 + off) 8 = true
  rightReduced : (tableInput s.mem (s.readReg64 .x1)).value < modulus
  tableRead : TableReads s.mem (stagedTableAddress s)
  inverseRead : s.mem.canRead (stagedTableAddress s + 48#64) 8 = true
  inverse : s.mem.read64 (stagedTableAddress s + 48#64) = BitVec.ofNat 64 negInverse
  table : tableInput s.mem (stagedTableAddress s) = modulusWords
  outputWrite : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  stackAligned : frameAddress s &&& 15#64 = 0#64
  stackReadable : ∀ i : Fin 4, s.mem.canRead (frameAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWritable : ∀ i : Fin 4, s.mem.canWrite (frameAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackLeft : apart (frameAddress s) 32 (s.readReg64 .x0) 48
  stackRight : apart (frameAddress s) 32 (s.readReg64 .x1) 48
  stackTable : apart (frameAddress s) 32 (stagedTableAddress s) 56
  outputStack : apart (s.readReg64 .x2) 48 (frameAddress s) 32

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

private theorem save_read (s : Arm64.State) (result : Words) (apart' : apart (s.readReg64 .x2) 48 (frameAddress s) 32)
    (i : Fin 4) :
    (Crypto.BlsFpNeg.ARM64.writeWords (frameMemory s) (s.readReg64 .x2) result).read64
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

theorem staged_serial (s : Arm64.State) (o : StagedOperands s) :
    let out := runDecoded stagedCode s
    ∃ result : Words,
      result.value = referenceValue (tableInput s.mem (s.readReg64 .x0)).value
        (tableInput s.mem (s.readReg64 .x1)).value ∧
      out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory s) (s.readReg64 .x2) result ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x0 = 0 ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 := by
  let prepared := stagedPrepared s
  let mid := runDecoded stagedBody prepared
  obtain ⟨targetReg, leftReg, rightReg, linkReg, mem, preparedStack, preparedPC, preparedStatus⟩ :=
    staged_prepared_facts s
  have table : prepared.pc + BitVec.ofNat 64 (Standard.arm64ModulusOffset - 28) = stagedTableAddress s := by
    rw [preparedPC]
    simp [stagedTableAddress, Standard.arm64ModulusOffset, BitVec.add_assoc]
  have left := frame_table s (s.readReg64 .x0) 48 o.stackLeft (by decide)
  have right := frame_table s (s.readReg64 .x1) 48 o.stackRight (by decide)
  have constants := frame_table s (stagedTableAddress s) 56 o.stackTable (by decide)
  have inv := frame_word s (stagedTableAddress s) 56 48 o.stackTable (by decide)
  obtain ⟨answer, value, output, link, stack, status⟩ := staged_body_serial prepared
    (by rw [mem, leftReg]; exact frame_read _ _ o.leftRead)
    (by intro offset member; rw [mem, rightReg]; exact writeWords_canRead _ _ _ _ _ _ (o.rightRead offset member))
    (by rw [mem, rightReg, right]; exact o.rightReduced)
    (by rw [table, mem]; exact frame_read _ _ o.tableRead)
    (by rw [table, mem]; exact writeWords_canRead _ _ _ _ _ _ o.inverseRead)
    (by rw [table, mem]; exact inv.trans o.inverse)
    (by rw [table, mem, constants]; exact o.table)
    (by intro i; rw [mem, targetReg]; simpa [frameMemory] using o.outputWrite i)
  rw [mem, leftReg, rightReg, left, right] at value
  rw [mem, targetReg] at output
  have stackAddress : mid.sp = frameAddress s := stack.trans preparedStack
  let reported := (mid.writeReg64 .x0 0).setPC (mid.pc + 4#64)
  have reportedStack : reported.sp = frameAddress s := by simpa [reported, Arm64.State.setPC, Arm64.State.writeReg64] using stackAddress
  have canRead : ∀ i : Fin 4, reported.mem.canRead (reported.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    simp only [reported, Arm64.State.setPC, Arm64.State.writeReg64] at reportedStack ⊢
    rw [stackAddress, output]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (o.stackReadable i))
  have leave := leave_effect reported (reportedStack ▸ o.stackAligned) canRead
  have removed (i : Fin 4) := save_read s answer o.outputStack i
  have restoredRegs := restored_saved reported s reportedStack (by intro i; simp only [reported, Arm64.State.setPC, Arm64.State.writeReg64]; rw [output]; exact removed i)
  have executable : runDecoded stagedCode s = restored reported := by
    rw [staged_code_parts, run_append, run_append, run_append, run_append,
      enter_effect s o.stackAligned o.stackWritable]
    change runDecoded leaveFrame (runDecoded [stagedStatus] mid) = _
    rw [staged_status_effect]
    exact leave
  dsimp only
  simp only [executable]
  refine ⟨answer, value, ?_, ?_, ?_, ?_, ?_, restoredRegs⟩
  · simpa [restored, reported, Arm64.State.setPC, Arm64.State.writeReg64] using output
  · simpa [restored, reported, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, Arm64.Reg.x0] using link.trans linkReg
  · change reported.sp + 32#64 = s.sp
    rw [reportedStack, frameAddress, BitVec.sub_add_cancel]
  · simpa [restored, reported, Arm64.State.setPC, Arm64.State.writeReg64] using status.trans preparedStatus
  · simp [restored, reported, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x21, Arm64.Reg.x22]

end Crypto.BlsFpMul.ARM64
