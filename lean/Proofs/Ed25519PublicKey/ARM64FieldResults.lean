import Proofs.Ed25519PublicKey.ARM64FieldImages
import Proofs.X25519Add.ARM64Equal

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (FieldElement Words RepresentsSum)
open Crypto.X25519.Add.ARM64 (readWords storeWords nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)
open Crypto.X25519.Mul (RepresentsProduct)

def fieldAt (s : Arm64.State) (address : BitVec 64) : FieldElement := (readWords s.mem address).bytes

def fieldReference : FieldOperation → FieldElement → FieldElement → FieldElement → Prop
  | .add => RepresentsSum
  | .sub => RepresentsDifference
  | .mul => RepresentsProduct

private theorem storeShape (m : Arm64.Memory) (p : BitVec 64) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by
  simp [storeWords, writeWords, nthWord]

private theorem stored_words (m : Arm64.Memory) (p : BitVec 64) (w : Words) :
    readWords (storeWords m p w) p = w := by
  have writes := storeShape m p w
  have h (i : Fin 4) :
      (storeWords m p w).read64 (p + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    rw [writes]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have lo : (storeWords m p w).read64 p = w.low := by simpa [nthWord] using h ⟨0, by decide⟩
  have loMid : (storeWords m p w).read64 (p + 8) = w.midLow := by simpa [nthWord] using h ⟨1, by decide⟩
  have hiMid : (storeWords m p w).read64 (p + 16) = w.midHigh := by simpa [nthWord] using h ⟨2, by decide⟩
  have hi : (storeWords m p w).read64 (p + 24) = w.high := by simpa [nthWord] using h ⟨3, by decide⟩
  unfold readWords
  rw [lo, loMid, hiMid, hi]

structure FieldResult (op : FieldOperation) (s out : Arm64.State) : Prop where
  value : fieldReference op (fieldAt s (s.readReg64 .x1)) (fieldAt s (s.readReg64 .x2))
    (fieldAt out (s.readReg64 .x0))
  stack : out.sp = s.sp
  returned : out.pc = s.readReg64 .lr
  status : out.status = s.status
  keeps : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s out

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem field_result (op : FieldOperation) (s : Arm64.State) (ready : FieldAccess op s) :
    FieldResult op s (runDecoded (fieldOperations op) s) := by
  cases op
  · obtain ⟨memory, pc, sp, live, correct⟩ := Crypto.X25519.Add.ARM64.serial s ready.operands
    refine ⟨?_, sp, pc, live, Crypto.X25519.Add.ARM64.frame s⟩
    rw [fieldAt, fieldAt, fieldAt, show (runDecoded (fieldOperations .add) s).mem = _ from memory, stored_words]
    exact correct
  · obtain ⟨memory, pc, sp, live, correct⟩ := Crypto.Curve25519Sub.ARM64.serial s ready.operands
    refine ⟨?_, sp, pc, live, Crypto.Curve25519Sub.ARM64.frame s⟩
    rw [fieldAt, fieldAt, fieldAt, show (runDecoded (fieldOperations .sub) s).mem = _ from memory, stored_words]
    exact correct
  · have stack := ready.stack rfl
    have result := Crypto.X25519.Mul.ARM64.serial_effect s ready.operands stack.1 stack.2
    refine ⟨?_, result.stack, result.ret, result.status, Crypto.X25519.Mul.ARM64.frame s⟩
    rw [fieldAt, fieldAt, fieldAt, show (runDecoded (fieldOperations .mul) s).mem = _ from result.memory, stored_words]
    exact Crypto.X25519.Mul.ARM64.result_reference s

set_option maxRecDepth 8192 in
theorem field_outside (op : FieldOperation) (s : Arm64.State) (ready : FieldAccess op s)
    (p : BitVec 64) (outside : 32 ≤ (p - s.readReg64 .x0).toNat)
    (frame : op = .mul → 64 ≤ (p - Crypto.X25519.Mul.ARM64.scratch s).toNat) :
    (runDecoded (fieldOperations op) s).mem.cells p = s.mem.cells p := by
  cases op
  · have memory := (Crypto.X25519.Add.ARM64.serial s ready.operands).1
    rw [show (runDecoded (fieldOperations .add) s).mem = _ from memory, storeShape]
    exact writeWords_outside _ _ _ 4 p outside
  · have memory := (Crypto.Curve25519Sub.ARM64.serial s ready.operands).1
    rw [show (runDecoded (fieldOperations .sub) s).mem = _ from memory, storeShape]
    exact writeWords_outside _ _ _ 4 p outside
  · have stack := ready.stack rfl
    have result := Crypto.X25519.Mul.ARM64.serial_effect s ready.operands stack.1 stack.2
    rw [show (runDecoded (fieldOperations .mul) s).mem = _ from result.memory, storeShape,
      writeWords_outside _ _ _ 4 p outside, Crypto.X25519.Mul.ARM64.stackImage]
    exact writeWords_outside _ _ _ 8 p (frame rfl)

end Crypto.Ed25519.PublicKey.ARM64
