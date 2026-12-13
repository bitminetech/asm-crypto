import Proofs.Ed25519Verify.RISCV64ScalarReplay
import Proofs.Ed25519Verify.RISCV64Caller
import Proofs.Ed25519Verify.X86Compare

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access Instruction Reg)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op execute scalar dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace BorrowedInstruction observePolyCode NativeOp)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.X25519.Add.ARM64 (readWords)
open private wordEquality from Proofs.Ed25519Verify.X86Compare

private def load (r b : Reg) (n : Nat) (bytes : Nat) : Op :=
  scalar (.load .double r b (BitVec.ofNat 64 n)) bytes
private def store (r b : Reg) (n : Nat) (bytes : Nat) : Op :=
  scalar (.store .double r b (BitVec.ofNat 64 n)) bytes

def zeroCode : List Op :=
  [scalar (.addi 5 0 0) 2, store 5 2 576 4, store 0 2 584 4, store 0 2 592 4, store 0 2 600 4]

def copyFieldCode (off : Nat) : List Op :=
  [load 5 2 0 2, store 5 2 off 2, load 5 2 8 2, store 5 2 (off + 8) 2,
    load 5 2 16 2, store 5 2 (off + 16) 2, load 5 2 24 2, store 5 2 (off + 24) 2]

private def compareLane (off : Nat) : List Op :=
  [load 5 2 off 2, load 7 18 off 4, scalar (.xor 5 5 7) 4, scalar (.or 6 6 5) 4]

def comparePrefix : List Op :=
  [scalar (.addi 6 0 0) 2] ++ compareLane 0 ++ compareLane 8 ++ compareLane 16 ++ compareLane 24

def setEqual : NativeOp := .core (.core (.setIfZero 6 6))
def flagCode : List Op := [store 6 19 0 4, scalar (.addi 10 0 0) 2, scalar (.jump 8) 2]
def scalarRejectCode : List Op := [store 0 19 0 4, scalar (.addi 10 0 0) 2]

set_option maxRecDepth 16000 in
theorem final_blocks_bytes :
    (parcels 76 5).mapM Crypto.Poly1305.RISCV64.decodeChunk = some zeroCode ∧
    (parcels 85 8).mapM Crypto.Poly1305.RISCV64.decodeChunk = some (copyFieldCode 256) ∧
    (parcels 97 8).mapM Crypto.Poly1305.RISCV64.decodeChunk = some (copyFieldCode 352) ∧
    (parcels 112 17).mapM Crypto.Poly1305.RISCV64.decodeChunk = some comparePrefix ∧
    (parcels 129 1).mapM Crypto.Ed25519.PublicKey.RISCV64.decodeNative = some [setEqual] ∧
    (parcels 130 3).mapM Crypto.Poly1305.RISCV64.decodeChunk = some flagCode ∧
    (parcels 133 2).mapM Crypto.Poly1305.RISCV64.decodeChunk = some scalarRejectCode := by
  decide +kernel

structure FlagEffect (s out : CPU) (v : Addr) : Prop where
  mem : out.mem = s.mem.write64 (s.reg 19) v
  pc : out.pc = s.pc + 6#64
  sp : out.reg 2 = s.reg 2
  status : out.reg 10 = 0#64

theorem scalarReject_effect (s : CPU) : FlagEffect s (execute scalarRejectCode s) 0 := by
  constructor <;>
    simp (config := {decide := true}) [scalarRejectCode, store, execute, scalar,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

private def compareWord (s : CPU) : Addr :=
  let a := readWords s.mem (s.reg 2)
  let b := readWords s.mem (s.reg 18)
  (((a.low ^^^ b.low) ||| (a.midLow ^^^ b.midLow)) ||| (a.midHigh ^^^ b.midHigh)) ||| (a.high ^^^ b.high)

theorem compare_zero (s : CPU) :
    compareWord s = 0#64 ↔ fieldAt s (s.reg 2) = fieldAt s (s.reg 18) := by
  simp only [compareWord, fieldAt, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  simpa only [and_assoc] using wordEquality (readWords s.mem (s.reg 2)) (readWords s.mem (s.reg 18))

def compared (s : CPU) := setEqual.step (execute comparePrefix s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem compared_effect (s : CPU) :
    (compared s).reg 6 = (if fieldAt s (s.reg 2) = fieldAt s (s.reg 18) then 1#64 else 0#64) ∧
    (compared s).reg 19 = s.reg 19 ∧ (compared s).mem = s.mem ∧
    (compared s).reg 2 = s.reg 2 ∧ (compared s).pc = s.pc + 62#64 := by
  simp only [← compare_zero]
  constructor
  · simp (config := {decide := true}) [compared, comparePrefix, compareLane, load, setEqual,
      NativeOp.step, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.load, CPU.reg, CPU.put, CPU.advance, CPU.write,
      compareWord, readWords, BitVec.add_assoc]
  · simp (config := {decide := true}) [compared, comparePrefix, compareLane, load, setEqual,
      NativeOp.step, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

end Crypto.Ed25519.Verify.RISCV64
