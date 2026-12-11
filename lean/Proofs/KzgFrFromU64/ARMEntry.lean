import Proofs.KzgFrFromBytes.ARMStart
import Proofs.KzgFrFromU64.ARMCode
import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add addWithCarry64_sub runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code writeWords writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def inputWord (value : BitVec 64) (i : Nat) : BitVec 64 := if i = 0 then value else 0
def argumentAddress (s : State) : BitVec 64 := s.sp - 32

def inputValue (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)

def prepared (s : State) : State :=
  let address := argumentAddress s
  let mem := writeWords s.mem address (inputWord (inputValue s)) 4
  let updated := ((((s.setMem mem).writeReg64 .sp address).writeReg64 .x9 (inputValue s)).writeReg64 .x2 (s.readReg64 .x1)).writeReg64 .x0 address
  (updated.writeReg64 .x1 (s.pc - 28#64 + BitVec.ofNat 64 arm64R2Offset)).setPC (s.pc + 28)

theorem allocate (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 32 false] s =
      (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4) := by
  have subtract : (AddWithCarry64 s.sp 18446744073709551583#64 true).1 = argumentAddress s :=
    addWithCarry64_sub s.sp 32#64
  simp [addressInput, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, subtract]

theorem move_address (s : State) :
    runDecoded [addressInput] s =
      (s.writeReg64 .x0 s.sp).setPC (s.pc + 4) := by
  simp [addressInput, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, addWithCarry64_add]

theorem load_input (s : State) (read : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    runDecoded [loadInput] s = (s.writeReg64 .x9 (inputValue s)).setPC (s.pc + 4#64) := by
  have h : s.mem.canRead (s.regs.read 0#5) 8 = true := read
  simp [loadInput, runDecoded, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.setPC, State.advancePC, MemWidth.bytes, Memory.readSized, inputValue, h]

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
theorem prepare_effect (s : State) (newAligned : (argumentAddress s) &&& 15#64 = 0#64)
    (read : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (write : ∀ i : Fin 4, s.mem.canWrite (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded prepareOperands s = prepared s := by
  let allocated := (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4)
  let start := (allocated.writeReg64 .x9 (inputValue s)).setPC (allocated.pc + 4)
  have readable : allocated.mem.canRead (allocated.readReg64 .x0) 8 = true := read
  have startSp : start.sp = argumentAddress s := rfl
  have startMem : start.mem = s.mem := rfl
  have firstAlign : start.spAligned = true := by simpa [State.spAligned, startSp] using newAligned
  have w0 : start.mem.canWrite (start.sp + 0) 8 = true := by simpa [startMem, startSp] using write ⟨0, by decide⟩
  have w1 : start.mem.canWrite (start.sp + 0 + 8) 8 = true := by simpa [startMem, startSp] using write ⟨1, by decide⟩
  let first := (start.setMem ((start.mem.write64 (start.sp + 0) (start.readReg64 .x9)).write64
    (start.sp + 0 + 8) (start.readReg64 .xzr))).setPC (start.pc + 4)
  have secondAlign : first.spAligned = true := firstAlign
  have w2 : first.mem.canWrite (first.sp + 16) 8 = true := by
    change (((start.mem.write64 _ _).write64 _ _).canWrite (start.sp + 16) 8 = true)
    simpa [startMem, startSp] using write ⟨2, by decide⟩
  have w3 : first.mem.canWrite (first.sp + 16 + 8) 8 = true := by
    change (((start.mem.write64 _ _).write64 _ _).canWrite (start.sp + 16 + 8) 8 = true)
    simpa [startMem, startSp, BitVec.add_assoc] using write ⟨3, by decide⟩
  rw [prepareOperands, execute_cons, allocate]
  change runDecoded (loadInput :: _) allocated = _
  rw [execute_cons, load_input _ readable]
  change runDecoded (.stp .W64 .x9 .xzr (.Offset .sp 0) :: _) start = prepared s
  rw [execute_cons, store_pair _ _ _ _ firstAlign w0 w1]
  change runDecoded (.stp .W64 .xzr .xzr (.Offset .sp 16) :: _) first = prepared s
  rw [execute_cons, store_pair _ _ _ _ secondAlign w2 w3, execute_cons, moveDestination, Crypto.Kzg.FrFromBytes.ARM64.copied_reg,
    execute_cons, move_address]
  simp [prepared, first, start, allocated, inputValue, addressRadix, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.setMem, State.setPC,
    State.advancePC, RegFile.write, RegFile.read, inputWord, writeWords, Reg.x1, Reg.x2, Reg.x9,
    Reg.xzr, addWithCarry64_add, arm64R2Offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]


theorem prepared_mem (s : State) :
    (prepared s).mem = writeWords s.mem (argumentAddress s) (inputWord (inputValue s)) 4 := rfl

theorem argument_value (s : State) :
    readLimbs (prepared s).mem (argumentAddress s) = (⟨inputValue s, 0, 0, 0⟩ : Words) := by
  have word (i : Fin 4) :
      (prepared s).mem.read64 (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) = inputWord (inputValue s) i.val :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  simp [readLimbs, inputWord] at a b c d ⊢
  exact ⟨a, b, c, d⟩

def locals (s : State) : BitVec 64 := s.sp - 128

def entered (s : State) : State := prepared (enteredState s 96)

structure EntryGrants (s : State) : Prop where
  stackAligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  localsAligned : locals s &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputRead : s.mem.canRead (s.readReg64 .x0) 8 = true
  localWrite : ∀ i : Fin 4, s.mem.canWrite (locals s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem entry_effect (s : State) (grants : EntryGrants s) : runDecoded beforeCall s = entered s := by
  have prologue : runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) s = enteredState s 96#64 :=
    enter_code s _ grants.stackAligned grants.savedAligned grants.saved
  rw [beforeCall, Crypto.Poly1305.ARM64.run_append]
  change runDecoded prepareOperands (runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) s) = entered s
  rw [prologue]
  have address : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  apply prepare_effect
  · rw [address]
    exact grants.localsAligned
  · exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grants.inputRead
  · intro i
    rw [address]
    simpa [enteredState, Crypto.HMACSHA256.ARM64.frameMem, State.setPC, State.writeReg64, State.setMem] using
      grants.localWrite i

structure EntryResult (s out : State) : Prop where
  stack : out.sp = locals s
  destination : out.readReg64 .x2 = s.readReg64 .x1
  source : out.readReg64 .x0 = locals s
  multiplier : out.readReg64 .x1 = s.pc + BitVec.ofNat 64 arm64R2Offset
  pc : out.pc = s.pc + 56#64
  status : out.status = s.status
  value : readLimbs out.mem (locals s) = (⟨inputValue (enteredState s 96#64), 0, 0, 0⟩ : Words)

theorem entered_result (s : State) : EntryResult s (entered s) := by
  have p : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  have value : (enteredState s 96#64).readReg64 .x1 = s.readReg64 .x1 := by
    simp [enteredState, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x1, Reg.x29, RegFile.read, RegFile.write, State.setMem, State.setPC]
  refine ⟨p, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [entered, prepared, enteredState, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x0, Reg.x1, Reg.x2, Reg.x9, Reg.x9, Reg.x29, RegFile.read, RegFile.write, State.setMem, State.setPC]
  · simpa [entered, prepared, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x1, Reg.x2, Reg.x9, RegFile.read, RegFile.write, State.setMem, State.setPC] using p
  · have hp : (enteredState s 96#64).pc = s.pc + 28#64 := rfl
    simp [entered, prepared, hp, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x2, RegFile.read, RegFile.write, State.setMem, State.setPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · change s.pc + 28#64 + 28#64 = s.pc + 56#64
    rw [BitVec.add_assoc]
    rfl
  · simpa [entered, ← p] using argument_value (enteredState s 96#64)

end Crypto.Kzg.FrFromU64.ARM64
