import Proofs.X25519.RISCV64FinalCalls
import Proofs.X25519.LinkedReduction
import Proofs.X25519.OutputContract

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Add (FieldElement ofLE_words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Invert (RepresentsInverse)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.Ed25519.Freeze (reduceWords)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)
open EthLib.Base.ByteOrder (ofLE)

def loadProduct : List Op :=
  [scalar (.load .double 13 2 480) 2, scalar (.load .double 14 2 488) 2,
    scalar (.load .double 15 2 496) 2, scalar (.load .double 16 2 504) 2]

set_option maxRecDepth 16384 in
theorem load_product_bytes :
    ((instructions.drop 164).take 4).mapM decodeChunk = some loadProduct := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem load_product (s : CPU) :
    let out := run loadProduct s
    outputWords out = readWords s.mem (s.reg 2 + 480#64) ∧ out.mem = s.mem ∧
      out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 18 ∧ out.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [loadProduct, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    outputWords, readWords, BitVec.add_assoc]

def reduceProduct (s : CPU) := Crypto.Poly1305.RISCV64.execute reduction (run loadProduct s)

theorem reduced_coordinate {s : CPU} {scalar u : FieldElement}
    {round : FieldImage} {last : Bool} {inverted : FieldElement}
    (projected : project round.residues last =
      ladderRemaining (decodeScalar scalar) (decodeU u % Crypto.X25519.Add.modulus) 255
        (LadderState.initial (decodeU u % Crypto.X25519.Add.modulus)))
    (inverse : RepresentsInverse (round.swap last .z2) inverted)
    (product : RepresentsProduct (round.swap last .x2) inverted (fieldImage s .temp)) :
    ofLE (outputWords (reduceProduct s)).bytes = sharedCoordinate scalar u := by
  have same : (outputWords (run loadProduct s)).bytes = fieldImage s .temp := by
    rw [(load_product s).1]
    rfl
  have quotient := affine_result_of_projection projected inverse product
  rw [reduceProduct, reduction_effect]
  rw [← same] at quotient
  rw [ofLE_words, Crypto.Ed25519.Freeze.reduceWords_value, ← ofLE_words]
  exact quotient

end Crypto.X25519.Ladder.RISCV64
