import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Ed25519PublicKey.PointArithmetic
import Proofs.X25519Add.RISCV64Replay
import Proofs.X25519Add.RISCV64Result
import Proofs.Curve25519Sub.RISCV64Replay
import Proofs.Curve25519Sub.RISCV64Result
import Proofs.X25519Mul.RISCV64Public

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.X25519.Add (Words FieldElement RepresentsSum)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)

def FieldOperation.program : FieldOperation → List Op
  | .add => Crypto.X25519.Add.RISCV64.program
  | .sub => Crypto.Curve25519Sub.RISCV64.program
  | .mul => Crypto.X25519.Mul.RISCV64.program

def FieldOperation.image : FieldOperation → List (Array UInt8)
  | .add => Ed25519PublicKeyImage.RISCV64.fe_add
  | .sub => Ed25519PublicKeyImage.RISCV64.fe_sub
  | .mul => Ed25519PublicKeyImage.RISCV64.fe_mul

def FieldOperation.reference : FieldOperation → FieldElement → FieldElement → FieldElement → Prop
  | .add => RepresentsSum
  | .sub => RepresentsDifference
  | .mul => RepresentsProduct

def fieldAt (s : CPU) (p : Addr) : FieldElement := (memoryWords s p).bytes

def fieldOutside (op : FieldOperation) (s : CPU) (p : Addr) : Prop :=
  32 ≤ (p - s.reg 10#5).toNat ∧ (op = .mul → 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat)

abbrev fieldKeeps (r : Reg) : Prop := r = 2#5 ∨ r = 8#5 ∨ r = 9#5 ∨ 18 ≤ r.toNat ∧ r.toNat ≤ 27

structure FieldSerialResult (op : FieldOperation) (s out : CPU) : Prop where
  value : op.reference (fieldAt s (s.reg 11#5)) (fieldAt s (s.reg 12#5)) (fieldAt out (s.reg 10#5))
  pc : out.pc = s.reg 1#5
  registers : ∀ r, fieldKeeps r → out.reg r = s.reg r
  memory : ∀ p, fieldOutside op s p → out.mem.cells p = s.mem.cells p

private theorem field_written (s out : CPU) (m : Arm64.Memory) (w : Words)
    (written : out.mem = Crypto.HMACSHA256.ARM64.writeWords m (s.reg 10#5) (Crypto.X25519.Mul.RISCV64.nthWord w) 4) :
    fieldAt out (s.reg 10#5) = w.bytes := by
  unfold fieldAt
  have word (i : Fin 4) :
      out.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) = Crypto.X25519.Mul.RISCV64.nthWord w i.val := by
    rw [written, writeWords_word _ _ _ 4 i.val i.isLt (by decide)]
  have same : memoryWords out (s.reg 10#5) = w := by
    unfold memoryWords
    have a : out.mem.read64 (s.reg 10#5) = w.low := by simpa [Crypto.X25519.Mul.RISCV64.nthWord] using word ⟨0, by decide⟩
    have b : out.mem.read64 (s.reg 10#5 + 8) = w.midLow := by
      exact word ⟨1, by decide⟩
    have c : out.mem.read64 (s.reg 10#5 + 16) = w.midHigh := by
      exact word ⟨2, by decide⟩
    have d : out.mem.read64 (s.reg 10#5 + 24) = w.high := by
      exact word ⟨3, by decide⟩
    rw [a, b, c, d]
  rw [same]

private theorem addWriteWords (s : CPU) (p : Addr) (w : Words) :
    Crypto.X25519.Add.RISCV64.writeWords s p w =
      Crypto.HMACSHA256.ARM64.writeWords s.mem p (Crypto.X25519.Mul.RISCV64.nthWord w) 4 := by
  simp [Crypto.X25519.Add.RISCV64.writeWords, Crypto.HMACSHA256.ARM64.writeWords,
    Crypto.X25519.Mul.RISCV64.nthWord]

private theorem heldAdd : ∀ r : Reg, fieldKeeps r → r ∉ Crypto.X25519.Add.RISCV64.localClobbers := by decide +kernel
private theorem heldSub : ∀ r : Reg, fieldKeeps r → r ∉ Crypto.Curve25519Sub.RISCV64.localClobbers := by decide +kernel
private theorem heldMul : ∀ r : Reg, fieldKeeps r → r = 2#5 ∨ r ∉ Crypto.X25519.Mul.RISCV64.localClobbers := by decide +kernel

private theorem add_result (s : CPU) (link : (s.reg 1#5).toNat % 2 = 0) :
    FieldSerialResult .add s (execute FieldOperation.add.program s) := by
  let out := execute FieldOperation.add.program s
  obtain ⟨mem, ret, relation⟩ := Crypto.X25519.Add.RISCV64.serial s
  rw [addWriteWords] at mem
  refine ⟨?_, ret.trans (align_link _ link),
    fun r h => Crypto.X25519.Add.RISCV64.native_registers s r (heldAdd r h), ?_⟩
  · change RepresentsSum _ _ (fieldAt out (s.reg 10#5))
    rw [field_written s out _ _ mem]
    exact relation
  · intro p outside
    change out.mem.cells p = _
    rw [show out.mem = _ from mem]
    exact writeWords_outside _ _ _ 4 p outside.1

private theorem sub_result (s : CPU) (link : (s.reg 1#5).toNat % 2 = 0) :
    FieldSerialResult .sub s (execute FieldOperation.sub.program s) := by
  let out := execute FieldOperation.sub.program s
  obtain ⟨mem, ret, relation⟩ := Crypto.Curve25519Sub.RISCV64.serial s
  rw [addWriteWords] at mem
  refine ⟨?_, ret.trans (align_link _ link),
    fun r h => Crypto.Curve25519Sub.RISCV64.native_registers s r (heldSub r h), ?_⟩
  · change RepresentsDifference _ _ (fieldAt out (s.reg 10#5))
    rw [field_written s out _ _ mem]
    exact relation
  · intro p outside
    change out.mem.cells p = _
    rw [show out.mem = _ from mem]
    exact writeWords_outside _ _ _ 4 p outside.1

private theorem mul_result (s : CPU) (link : (s.reg 1#5).toNat % 2 = 0) :
    FieldSerialResult .mul s (execute FieldOperation.mul.program s) := by
  let out := execute FieldOperation.mul.program s
  have ser := Crypto.X25519.Mul.RISCV64.serial_effect s
  refine ⟨?_, ser.ret.trans (align_link _ link), ?_, ?_⟩
  · change RepresentsProduct _ _ (fieldAt out (s.reg 10#5))
    rw [field_written s out _ _ ser.memory]
    exact Crypto.X25519.Mul.RISCV64.answer_reference s
  · intro r h
    rcases heldMul r h with rfl | bottom
    · exact ser.stack
    · exact Crypto.X25519.Mul.RISCV64.native_registers s r bottom
  · intro p outside
    change out.mem.cells p = _
    rw [show out.mem = _ from ser.memory, writeWords_outside _ _ _ 4 p outside.1]
    unfold Crypto.X25519.Mul.RISCV64.stackImage
    exact writeWords_outside _ _ _ 8 p (outside.2 rfl)

theorem field_result (op : FieldOperation) (s : CPU) (link : (s.reg 1#5).toNat % 2 = 0) :
    FieldSerialResult op s (execute op.program s) := by
  cases op
  · exact add_result s link
  · exact sub_result s link
  · exact mul_result s link

end Crypto.Ed25519.PublicKey.RISCV64
