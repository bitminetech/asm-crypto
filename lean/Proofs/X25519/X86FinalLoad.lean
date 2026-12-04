import Proofs.X25519.X86Entry
import Proofs.X25519.X86FieldImage
import Proofs.X25519.LinkedReduction
import Proofs.X25519.OutputContract
import Proofs.X25519.LadderFunctional

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.X25519.Add.X86_64 (resultWords memoryWords)
open Crypto.X25519.Add (FieldElement ofLE_words)
open Crypto.X25519.Invert (RepresentsInverse)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.Ed25519.Freeze (reduceWords)
open EthLib.Base.ByteOrder (ofLE)

def loadProduct : List Instr :=
  [loadWord .r8 .rsp 480 8, loadWord .r9 .rsp 488 8, loadWord .r10 .rsp 496 8, loadWord .r11 .rsp 504 8]

set_option maxRecDepth 16384 in
theorem load_product_bytes :
    ((instructions.drop 155).take 4).mapM decodeChunk = some loadProduct := by decide +kernel

set_option maxRecDepth 8192 in
theorem load_product (s : Cpu) (live : s.ms = none) :
    let out := execute loadProduct s
    resultWords out = memoryWords s (s.regs.get .rsp + 480#64) ∧
      out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.rip = s.rip + 32#64 ∧ out.ms = none := by
  simp only [loadProduct, execute, List.foldl_cons, List.foldl_nil, load_qword, live, resultWords,
    memoryWords, BitVec.add_assoc]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]

def reducedOutput (s : Cpu) : Cpu := execute reduction (execute loadProduct s)

theorem reduced_output {s : Cpu} {scalar u : FieldElement} (live : s.ms = none)
    {words : FieldImage} {last : Bool} {inverted : FieldElement}
    (projected : project words.residues last =
      ladderRemaining (decodeScalar scalar) (decodeU u % Crypto.X25519.Add.modulus) 255
        (LadderState.initial (decodeU u % Crypto.X25519.Add.modulus)))
    (inverse : RepresentsInverse (words.swap last .z2) inverted)
    (product : RepresentsProduct (words.swap last .x2) inverted (fieldImage s .temp)) :
    ofLE (resultWords (reducedOutput s)).bytes = sharedCoordinate scalar u := by
  have ⟨loaded, _, _, _, _, loadedAlive⟩ := load_product s live
  have same : (resultWords (execute loadProduct s)).bytes = fieldImage s .temp := by
    rw [loaded, fieldImage_words]
    rfl
  have quotient := affine_result_of_projection projected inverse product
  have result := (reduction_effect (execute loadProduct s) loadedAlive).1
  rw [reducedOutput, result]
  rw [← same] at quotient
  rw [ofLE_words, Crypto.Ed25519.Freeze.reduceWords_value, ← ofLE_words]
  exact quotient

end Crypto.X25519.Ladder.X86_64
