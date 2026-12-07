import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64RoundLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.Reference.SHA512Block (State Word)

def hashAddress (s : Arm64.State) : Word := s.readReg64 .x0

def feedRegister (i : Nat) : Arm64.Reg := .gpr (BitVec.ofNat 5 (5 + i))

def digestWord (s : Arm64.State) (i : Nat) : Word :=
  s.mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i))

def feedPair (i : Nat) : List Arm64.Instr :=
  let first := feedRegister (2 * i)
  let next := feedRegister (2 * i + 1)
  let addr : Arm64.AddrMode := .Offset .x0 (BitVec.ofNat 64 (16 * i))
  [.ldp .W64 false .x13 .x14 addr,
    .addSubShift .W64 .ADD first first .x13 .LSL 0,
    .addSubShift .W64 .ADD next next .x14 .LSL 0,
    .stp .W64 first next addr]

def feedImage := (Crypto.SHA512Blocks.Image.ARM64.drop 212).take 16

theorem feed_decodes : Crypto.Poly1305.ARM64.checkStraightLine
    (Crypto.Poly1305.ARM64.routineImage feedImage) 0 ((List.range 4).flatMap feedPair) = true := by
  decide +kernel

structure FeedAccess (s : Arm64.State) : Prop where
  read : ∀ i : Fin 8, s.mem.canRead (hashAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 8, s.mem.canWrite (hashAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true

def hashValue (s : Arm64.State) (i : Nat) : Word := s.readReg64 (feedRegister i)

def digestSum (s : Arm64.State) (i : Nat) : Word := digestWord s i + hashValue s i

structure FeedPairResult (s out : Arm64.State) (i : Fin 4) : Prop where
  memory : out.mem =
    (s.mem.write64 (hashAddress s + BitVec.ofNat 64 (16 * i.val)) (digestSum s (2 * i.val))).write64
      (hashAddress s + BitVec.ofNat 64 (16 * i.val + 8)) (digestSum s (2 * i.val + 1))
  hashPtr : hashAddress out = hashAddress s
  status : out.status = s.status
  counter : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 16#64
  preserved : ∀ j : Fin 8, j.val ≠ 2 * i.val → j.val ≠ 2 * i.val + 1 →
    hashValue out j.val = hashValue s j.val

private def feedPairState (s : Arm64.State) (i : Nat) : Arm64.State :=
  let p := hashAddress s + BitVec.ofNat 64 (16 * i)
  let lo := s.mem.read64 p
  let hi := s.mem.read64 (p + 8#64)
  let a := hashValue s (2 * i) + lo
  let b := hashValue s (2 * i + 1) + hi
  let temporaries := (s.writeReg64 .x13 lo).writeReg64 .x14 hi
  let first := temporaries.writeReg64 (feedRegister (2 * i)) a
  let regs := first.writeReg64 (feedRegister (2 * i + 1)) b
  let mem := (s.mem.write64 p a).write64 (p + 8#64) b
  (regs.setMem mem).setPC (s.pc + 16#64)

private theorem feedOffset (i : Nat) : 8 * (2 * i) = 16 * i := by omega
private theorem feedOffsetHigh (i : Nat) :
    BitVec.ofNat 64 (16 * i) + 8#64 = BitVec.ofNat 64 (8 * (2 * i + 1)) := by
  rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega, BitVec.ofNat_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem feedPair_shape (s : Arm64.State) (access : FeedAccess s) (i : Fin 4) :
    runDecoded (feedPair i.val) s = feedPairState s i.val := by
  let p := hashAddress s + BitVec.ofNat 64 (16 * i.val)
  have h₁ : s.mem.canRead p 8 = true := by
    have granted := access.read ⟨2 * i.val, by have := i.isLt; omega⟩
    simpa only [p, feedOffset] using granted
  have h₂ : s.mem.canRead (p + 8#64) 8 = true := by
    have granted := access.read ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    simpa only [p, BitVec.add_assoc, feedOffsetHigh] using granted
  have w₁ : s.mem.canWrite p 8 = true := by
    have granted := access.write ⟨2 * i.val, by have := i.isLt; omega⟩
    simpa only [p, feedOffset] using granted
  have w₂ : s.mem.canWrite (p + 8#64) 8 = true := by
    have granted := access.write ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    simpa only [p, BitVec.add_assoc, feedOffsetHigh] using granted
  fin_cases i <;>
    simp (config := {decide := true}) [p, hashAddress, Arm64.State.readReg64, Arm64.RegFile.read,
      BitVec.add_assoc] at h₁ h₂ w₁ w₂
  all_goals
    simp (config := {decide := true}) [feedPair, feedPairState, runDecoded, feedRegister, hashAddress, hashValue,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add,
      h₁, h₂, w₁, w₂, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem feedPair_effect (s : Arm64.State) (access : FeedAccess s) (i : Fin 4) :
    FeedPairResult s (runDecoded (feedPair i.val) s) i := by
  rw [feedPair_shape s access i]
  refine ⟨?_, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · unfold feedPairState digestSum digestWord
    simp only [Arm64.State.setPC, Arm64.State.setMem, feedOffset,
      BitVec.add_assoc, ← feedOffsetHigh, BitVec.add_comm]
    rw [show BitVec.ofNat 64 (16 * i.val + 8) = BitVec.ofNat 64 (16 * i.val) + 8#64 from BitVec.ofNat_add _ _]
    ac_rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · intro j first second
    fin_cases i <;> fin_cases j <;>
      simp_all (config := {decide := true}) [feedPairState, hashValue, feedRegister,
        Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
        Arm64.State.setPC, Arm64.State.setMem]

end Crypto.SHA512Block.ARM64
