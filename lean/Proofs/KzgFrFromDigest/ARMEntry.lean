import Proofs.KzgFrFromDigest.ARMCode
import Proofs.KzgFrMul.ARMEqual
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.Kzg.FrFromDigest.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add addWithCarry64_sub runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code writeWords writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def inputWord (w : Words) : Nat → BitVec 64
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def argumentAddress (s : State) : BitVec 64 := s.sp - 32

def loadAndSwap : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset .x0 0),
   .ldp .W64 false .x10 .x9 (.Offset .x0 16),
   .dataProc1 .W64 .REV .x9 .x9,
   .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11,
   .dataProc1 .W64 .REV .x12 .x12]

def loadedWords (s : State) : State :=
  let w := digestWords s.mem (s.readReg64 .x0)
  let first := ((s.writeReg64 .x9 w.low).writeReg64 .x10 w.midLow).writeReg64 .x11 w.midHigh
  (first.writeReg64 .x12 w.high).setPC (s.pc + 24#64)

def prepared (s : State) : State :=
  let address := argumentAddress s
  let w := digestWords s.mem (s.readReg64 .x0)
  let mem := writeWords s.mem address (inputWord w) 4
  let saved := (((loadedWords s).setMem mem).writeReg64 .sp address).writeReg64 .x2 (s.readReg64 .x1)
  let updated := saved.writeReg64 .x0 address
  (updated.writeReg64 .x1 (s.pc - 28#64 + BitVec.ofNat 64 arm64R2Offset)).setPC (s.pc + 48#64)

structure DigestGrant (s : State) : Prop where
  first : s.mem.canRead (s.readReg64 .x0) 8 = true
  second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  third : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true
  fourth : s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2800000 in
theorem load_digest (s : State) (grant : DigestGrant s) :
    runDecoded loadAndSwap s = loadedWords s := by
  have h0 : s.mem.canRead (s.regs.regs 0#5) 8 = true := grant.first
  have h1 : s.mem.canRead (s.regs.regs 0#5 + 8#64) 8 = true := grant.second
  have h2 : s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true := grant.third
  have h3 : s.mem.canRead (s.regs.regs 0#5 + 24#64) 8 = true := grant.fourth
  simp (config := {decide := true}) [loadAndSwap, loadedWords, runDecoded, execInstWithSvc, execLdp, execDataProc1,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    digestWords, ← reverse_load_word, h0, h1, h2, h3, BitVec.add_assoc]
  try funext i
  all_goals simp_all

theorem allocate (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 32 false] s =
      (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4) := by
  have subtract : (AddWithCarry64 s.sp 18446744073709551583#64 true).1 = argumentAddress s :=
    addWithCarry64_sub s.sp 32#64
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, subtract]

theorem move_destination (s : State) :
    runDecoded [moveDestination] s =
      (s.writeReg64 .x2 (s.readReg64 .x1)).setPC (s.pc + 4) := by
  simp [moveDestination, runDecoded, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPC, State.advancePC]

theorem move_address (s : State) :
    runDecoded [addressInput] s =
      (s.writeReg64 .x0 s.sp).setPC (s.pc + 4) := by
  simp [addressInput, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem prepare_effect (s : State) (newAligned : (argumentAddress s) &&& 15#64 = 0#64)
    (read : DigestGrant s)
    (write : ∀ i : Fin 4, s.mem.canWrite (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded prepareOperands s = prepared s := by
  let start := (s.writeReg64 .sp (argumentAddress s)).setPC (s.pc + 4)
  have reads : DigestGrant start := by
    cases read
    constructor <;> assumption
  let marked := loadedWords start
  have markedSp : marked.sp = argumentAddress s := rfl
  have markedMem : marked.mem = s.mem := rfl
  have firstAlign : marked.spAligned = true := by simpa [State.spAligned, markedSp] using newAligned
  have w0 : marked.mem.canWrite (marked.sp + 0) 8 = true := by simpa [markedMem, markedSp] using write 0
  have w1 : marked.mem.canWrite (marked.sp + 0 + 8) 8 = true := by simpa [markedMem, markedSp] using write 1
  let first := (marked.setMem ((marked.mem.write64 (marked.sp + 0) (marked.readReg64 .x9)).write64
    (marked.sp + 0 + 8) (marked.readReg64 .x10))).setPC (marked.pc + 4)
  have w2 : first.mem.canWrite (first.sp + 16) 8 = true := by
    change (((marked.mem.write64 _ _).write64 _ _).canWrite (marked.sp + 16) 8 = true)
    simpa [markedMem, markedSp] using write 2
  have w3 : first.mem.canWrite (first.sp + 16 + 8) 8 = true := by
    change (((marked.mem.write64 _ _).write64 _ _).canWrite (marked.sp + 16 + 8) 8 = true)
    simpa [markedMem, markedSp, BitVec.add_assoc] using write 3
  rw [prepareOperands, execute_cons, allocate]
  change runDecoded (loadAndSwap ++ _) start = prepared s
  rw [Crypto.Poly1305.ARM64.run_append, load_digest _ reads]
  change runDecoded (.stp .W64 .x9 .x10 (.Offset .sp 0) :: _) marked = prepared s
  rw [execute_cons, store_pair _ _ _ _ firstAlign w0 w1]
  change runDecoded (.stp .W64 .x11 .x12 (.Offset .sp 16) :: _) first = prepared s
  rw [execute_cons, store_pair first _ _ _ firstAlign w2 w3]
  change runDecoded [moveDestination, addressInput, addressRadix] _ = _
  rw [execute_cons, move_destination, execute_cons, move_address]
  simp [prepared, first, marked, start, loadedWords, runDecoded, execInstWithSvc, addressRadix,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.setMem, State.setPC,
    State.advancePC, RegFile.write, RegFile.read, inputWord, writeWords, Reg.x0, Reg.x1, Reg.x2,
    addWithCarry64_add, arm64R2Offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem argument_value (s : State) :
    readLimbs (prepared s).mem (argumentAddress s) = digestWords s.mem (s.readReg64 .x0) := by
  have word (i : Fin 4) :
      (prepared s).mem.read64 (argumentAddress s + BitVec.ofNat 64 (8 * i.val)) =
        inputWord (digestWords s.mem (s.readReg64 .x0)) i.val :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  simp only [inputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero, BitVec.add_zero] at a b c d
  change (prepared s).mem.read64 (argumentAddress s + 16#64) = _ at c
  change (prepared s).mem.read64 (argumentAddress s + 24#64) = _ at d
  unfold readLimbs
  rw [a, b, c, d]

def locals (s : State) : BitVec 64 := s.sp - 128

def entered (s : State) : State := prepared (enteredState s 96)

structure EntryGrants (s : State) : Prop where
  stackAligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  localsAligned : locals s &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  sourceRead : DigestGrant s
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
  · have g := grants.sourceRead
    cases g
    constructor <;> simp_all [enteredState, Crypto.HMACSHA256.ARM64.frameMem,
      Crypto.HMACSHA256.ARM64.writeWords_canRead, State.setMem, State.setPC, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x29]
  · intro i
    rw [address]
    simpa [enteredState, Crypto.HMACSHA256.ARM64.frameMem, State.setPC, State.writeReg64, State.setMem] using
      grants.localWrite i

structure EntryResult (s out : State) : Prop where
  stack : out.sp = locals s
  destination : out.readReg64 .x2 = s.readReg64 .x1
  source : out.readReg64 .x0 = locals s
  multiplier : out.readReg64 .x1 = s.pc + BitVec.ofNat 64 arm64R2Offset
  pc : out.pc = s.pc + 76#64
  status : out.status = s.status
  value : readLimbs out.mem (locals s) = digestWords (enteredState s 96#64).mem (s.readReg64 .x0)

theorem entered_result (s : State) : EntryResult s (entered s) := by
  have p : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  have value : (enteredState s 96#64).readReg64 .x0 = s.readReg64 .x0 := by
    simp [enteredState, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x0, Reg.x1, Reg.x29, RegFile.read, RegFile.write, State.setMem, State.setPC]
  refine ⟨p, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [entered, prepared, loadedWords, enteredState, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x0, Reg.x1, Reg.x1, Reg.x2, Reg.x29, RegFile.read, RegFile.write, State.setMem, State.setPC]
  · simpa [entered, prepared, loadedWords, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x0, Reg.x1, Reg.x1, Reg.x2, RegFile.read, RegFile.write, State.setMem, State.setPC] using p
  · have hp : (enteredState s 96#64).pc = s.pc + 28#64 := rfl
    simp [entered, prepared, loadedWords, hp, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      Reg.x1, Reg.x2, RegFile.read, RegFile.write, State.setMem, State.setPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · change s.pc + 28#64 + 48#64 = s.pc + 76#64
    rw [BitVec.add_assoc]
    rfl
  · simpa [entered, ← p, value] using argument_value (enteredState s 96#64)

end Crypto.Kzg.FrFromDigest.ARM64
