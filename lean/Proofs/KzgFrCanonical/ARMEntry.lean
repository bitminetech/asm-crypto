import Proofs.KzgFrCanonical.ARMCode
import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.FrCanonical.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add addWithCarry64_sub runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code writeWords writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def oneWord (i : Nat) : BitVec 64 := if i = 0 then 1 else 0
def argumentAddress (s : State) : BitVec 64 := s.sp - 32

def prepared (s : State) : State :=
  let address := argumentAddress s
  let mem := writeWords s.mem address oneWord 4
  let updated := ((s.setMem mem).writeReg64 .sp address).writeReg64 .x9 1
  ((updated.writeReg64 .x2 (s.readReg64 .x1)).writeReg64 .x1 address).setPC (s.pc + 24)

theorem allocate (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 32 false] s =
      (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4) := by
  have subtract : (AddWithCarry64 s.sp 18446744073709551583#64 true).1 = argumentAddress s :=
    addWithCarry64_sub s.sp 32#64
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, subtract]

theorem move_one (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x9 1 0] s =
      (s.writeReg64 .x9 1).setPC (s.pc + 4) := by
  simp [runDecoded, execInstWithSvc, execMoveWide, State.readReg, State.writeReg, State.writeReg64,
    State.setPC, State.advancePC, Reg.x9]

theorem move_destination (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x2 .x1 0 false] s =
      (s.writeReg64 .x2 (s.readReg64 .x1)).setPC (s.pc + 4) := by
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg64, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add, Reg.x1]

theorem move_address (s : State) :
    runDecoded [.addSubImm .W64 .ADD .x1 .sp 0 false] s =
      (s.writeReg64 .x1 s.sp).setPC (s.pc + 4) := by
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

theorem store_pair (s : State) (first second : Reg) (off : BitVec 64)
    (align : s.spAligned = true)
    (writeFirst : s.mem.canWrite (s.sp + off) 8 = true)
    (writeSecond : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    runDecoded [.stp .W64 first second (.Offset .sp off)] s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 first)).write64 (s.sp + off + 8)
        (s.readReg64 second))).setPC (s.pc + 4) := by
  simp [runDecoded, execInstWithSvc, execStp, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg,
    State.readReg, State.writeReg, State.readReg64, State.setPC, State.advancePC, State.setMem,
    MemWidth.bytes, Memory.writeSized, align, writeFirst, writeSecond]
  have ready : s.mem.canWrite (s.sp + off + 8#64) 8 = true := writeSecond
  simp only [checkRegSPAligned, align, ready, Bool.true_eq_false, if_false]

private theorem execute_cons (first : Instr) (rest : List Instr) (s : State) :
    runDecoded (first :: rest) s = runDecoded rest (runDecoded [first] s) := rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem place_one (s : State) (newAligned : (argumentAddress s) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 4, s.mem.canWrite (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded placeOne s = prepared s := by
  let start := (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4)
  let marked := (start.writeReg64 .x9 1).setPC (start.pc + 4)
  have markedSp : marked.sp = argumentAddress s := rfl
  have markedMem : marked.mem = s.mem := rfl
  have firstAlign : marked.spAligned = true := by simpa [State.spAligned, markedSp] using newAligned
  have w0 : marked.mem.canWrite (marked.sp + 0) 8 = true := by simpa [markedMem, markedSp] using write ⟨0, by decide⟩
  have w1 : marked.mem.canWrite (marked.sp + 0 + 8) 8 = true := by simpa [markedMem, markedSp] using write ⟨1, by decide⟩
  let first := (marked.setMem ((marked.mem.write64 (marked.sp + 0) (marked.readReg64 .x9)).write64
    (marked.sp + 0 + 8) (marked.readReg64 .xzr))).setPC (marked.pc + 4)
  have secondAlign : first.spAligned = true := firstAlign
  have w2 : first.mem.canWrite (first.sp + 16) 8 = true := by
    change (((marked.mem.write64 _ _).write64 _ _).canWrite (marked.sp + 16) 8 = true)
    simpa [markedMem, markedSp] using write ⟨2, by decide⟩
  have w3 : first.mem.canWrite (first.sp + 16 + 8) 8 = true := by
    change (((marked.mem.write64 _ _).write64 _ _).canWrite (marked.sp + 16 + 8) 8 = true)
    simpa [markedMem, markedSp, BitVec.add_assoc] using write ⟨3, by decide⟩
  rw [placeOne, execute_cons, allocate, execute_cons, move_one]
  change runDecoded [.stp .W64 .x9 .xzr (.Offset .sp 0), .stp .W64 .xzr .xzr (.Offset .sp 16),
    .addSubImm .W64 .ADD .x2 .x1 0 false, .addSubImm .W64 .ADD .x1 .sp 0 false] marked = prepared s
  rw [execute_cons, store_pair _ _ _ _ firstAlign w0 w1]
  change runDecoded [.stp .W64 .xzr .xzr (.Offset .sp 16), .addSubImm .W64 .ADD .x2 .x1 0 false,
    .addSubImm .W64 .ADD .x1 .sp 0 false] first = prepared s
  rw [execute_cons, store_pair _ _ _ _ secondAlign w2 w3, execute_cons, move_destination, move_address]
  simp [prepared, first, marked, start, State.readReg64, State.writeReg64, State.readReg,
    State.writeReg, State.setMem, State.setPC, RegFile.write, RegFile.read,
    oneWord, writeWords, Reg.x1, Reg.x9, Reg.x2, Reg.xzr, BitVec.add_assoc]

theorem argument_value (s : State) :
    readLimbs (prepared s).mem (argumentAddress s) = (⟨1, 0, 0, 0⟩ : Words) := by
  have word (i : Fin 4) :
      (prepared s).mem.read64 (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) = oneWord i.val :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  simp [readLimbs, oneWord] at a b c d ⊢
  exact ⟨a, b, c, d⟩

def locals (s : State) : BitVec 64 := s.sp - 128

def entered (s : State) : State := prepared (enteredState s 96)

structure EntryGrants (s : State) : Prop where
  stackAligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  localsAligned : locals s &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  localWrite : ∀ i : Fin 4, s.mem.canWrite (locals s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem entry_effect (s : State) (grants : EntryGrants s) : runDecoded beforeCall s = entered s := by
  have prologue : runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) s = enteredState s 96#64 :=
    enter_code s _ grants.stackAligned grants.savedAligned grants.saved
  rw [beforeCall, Crypto.Poly1305.ARM64.run_append]
  change runDecoded placeOne (runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) s) = entered s
  rw [prologue]
  have address : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  apply place_one
  · rw [address]
    exact grants.localsAligned
  · intro i
    rw [address]
    simpa [enteredState, Crypto.HMACSHA256.ARM64.frameMem, State.setPC, State.writeReg64, State.setMem] using
      grants.localWrite i

structure EntryResult (s out : State) : Prop where
  stack : out.sp = locals s
  destination : out.readReg64 .x2 = s.readReg64 .x1
  source : out.readReg64 .x0 = s.readReg64 .x0
  multiplier : out.readReg64 .x1 = locals s
  pc : out.pc = s.pc + 52#64
  status : out.status = s.status
  value : readLimbs out.mem (locals s) = (⟨1, 0, 0, 0⟩ : Words)

theorem entered_result (s : State) : EntryResult s (entered s) := by
  have p : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  refine ⟨p, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [entered, prepared, enteredState, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x0, Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x29, RegFile.read, RegFile.write, State.setMem, State.setPC]
  · simp [entered, prepared, enteredState, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x29, RegFile.read, RegFile.write, State.setMem, State.setPC]
  · have argument : (prepared (enteredState s 96#64)).readReg64 .x1 = argumentAddress (enteredState s 96#64) := by
      simp [prepared, State.readReg64, State.writeReg64, State.readReg, State.writeReg, Reg.x1, Reg.x2,
        RegFile.read, RegFile.write, State.setMem, State.setPC]
    exact argument.trans p
  · change s.pc + 28#64 + 24#64 = s.pc + 52#64
    rw [BitVec.add_assoc]
    rfl
  · simpa [entered, ← p] using argument_value (enteredState s 96#64)

end Crypto.Kzg.FrCanonical.ARM64
