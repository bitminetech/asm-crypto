import Proofs.BlsG1Mul.ARMStandardAmbient
import Proofs.KzgG1Fft.ARMAddService

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.ARM64.Standard

namespace Session.Multiply
variable {w : Session} {s t : State} {b : Bool} {c : Cursor}

def address (w : Session) := receiver w.base .mul

structure Code (rom : Region → Prop) (base : Address) (s : State) : Prop where
  loaded : (Crypto.BlsG1Mul.ARM64.Standard.program base).CodeLoaded s.mem
  doubleText : ∀ i, rom (Crypto.BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) i)
  doublePool : ∀ op, rom (Crypto.BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op)
  addText : ∀ i, rom (Crypto.BlsG1Add.Standard.ARM64.imageRegion (addBase base) i)
  addPool : ∀ op, rom (Crypto.BlsG1Add.Standard.ARM64.constantPool (addBase base) op)
  singleton : rom (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base))
  doubleLoaded : BlsG1Double.Standard.ARM64.ImagesLoaded (doubleBase base) s
  doublePoolRead : ∀ op a, (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).Contains a → s.mem.canRead a 1 = true
  doubleModulus : ∀ op, readWords s.mem (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).base = BlsFpNeg.modulusWords
  doubleInverse : s.mem.read64 ((BlsG1Double.Standard.ARM64.constantPool (doubleBase base) .mul).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  addLoaded : BlsG1Add.Standard.ARM64.ImagesLoaded (addBase base) s
  addPoolRead : ∀ op a, (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).Contains a → s.mem.canRead a 1 = true
  addModulus : ∀ op, readWords s.mem (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).base = BlsFpNeg.modulusWords
  addInverse : s.mem.read64 ((BlsG1Add.Standard.ARM64.constantPool (addBase base) .mul).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  oneRead : ∀ a, (BlsG1Add.Standard.ARM64.onePool (addBase base)).Contains a → s.mem.canRead a 1 = true
  one : (readWords s.mem (BlsG1Add.Standard.ARM64.onePool (addBase base)).base).value = 2^384 % BlsFpNeg.modulus

def Loaded (k : Storage w) := ∀ (b : Bool) (s : State), SameImage k.rom (w.entry b) s →
  s.pc = address w → Code k.rom (address w) s

variable (k : Storage w) (h : w.Incoming b .mul c s)

include h k in
theorem space : Scratch w.frame (outerStack s) := by
  rw [outerStack,h.stack]
  exact Scratch.slice w.layout.good (below := 1952) (by decide) k.room

include h in
theorem input : entryPoint s = hiSlot w.req c := by
  unfold entryPoint
  rw [h.params.1]
  rfl

include h in
theorem exponent : entryScalar s = Crypto.Kzg.G1Fft.scalar w.frame := by
  unfold entryScalar
  rw [h.params.2.1]
  rfl

include h in
theorem output : entryOutput s = mulSlot w.frame := by
  unfold entryOutput
  rw [h.params.2.2 (.inl rfl)]
  rfl

include h in
theorem point : Crypto.BlsG1Neg.Valid (readPoint (view s) (s.readReg64 .x0)) ∧
    onCurve (decode (readPoint (view s) (s.readReg64 .x0))) := by
  rw [h.params.1]
  exact h.input

include h in
theorem represented : pointValue (view s) (s.readReg64 .x0) = coordinates (decode (readPoint (view s) (s.readReg64 .x0))) :=
  (Crypto.BlsG1Double.point_value _ _).trans (Crypto.BlsG1Double.decode_coordinates _ (point h).1).symm

#print axioms space
#print axioms represented
end Session.Multiply

end Crypto.Kzg.G1Fft.ARM64
