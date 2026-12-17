import Proofs.BlsG1Mul.X86ADXAmbient
import Proofs.KzgG1Fft.X86AddService

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned stackAndLink entryLink ScalarPublic ScalarResult)

namespace Session.MultiplyADX
variable {w : Session} {s t : Cpu} {b : Bool} {c : Cursor}

def address (w : Session) := receiver w.adx w.base .mul

structure Code (rom : Region → Prop) (base : Address) (authority : Authority) (s : Cpu) : Prop where
  text : ∀ i, rom (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageRegion base i)
  doublePool : ∀ op, rom (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op)
  addPool : ∀ op, rom (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op)
  singleton : rom (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base))
  loaded : ∀ i, loaded ((family base).bytes i) ((family base).address i) s
  codeAccess : ∀ i j, j < byteLength ((family base).bytes i) →
    canonical ((family base).address i+BitVec.ofNat 64 j) = true ∧
      authority.executable ((family base).address i+BitVec.ofNat 64 j)
  literalRead : ∀ p, literalAt base p → canonical p = true ∧ authority.readable p
  doubleModulus : ∀ op, readWords (byteView s.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).base = modulusWords
  addModulus : ∀ op, readWords (byteView s.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).base = modulusWords
  doubleInverse : s.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addInverse : s.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  one : (readWords (byteView s.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).base).value = 2^384 % modulus
  doubleTarget : canonical (doubleBase base) = true
  addTarget : canonical (addBase base) = true
  doubleCallee : ∀ stage ∈ Crypto.BlsG1Double.Standard.stages, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.callee (doubleBase base) stage) = true
  doubleResume : ∀ off ∈ Crypto.BlsG1Double.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.resume (doubleBase base) off) = true
  addCallee : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.callee (addBase base) stage) = true
  addResume : ∀ off ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) off) = true
  addDouble : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .double) = true
  addSelector : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .selector) = true
  doubleReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 792) = true
  selectorReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 806) = true

def Loaded (k : Storage w) := (w.adx = true → ∀ (b : Bool) (s : Cpu), SameImage k.rom (w.entry b) s →
  s.rip = address w → Code k.rom (address w) (w.auth b) s)

variable (k : Storage w) (h : w.Incoming b .mul c s)

include h k in
theorem space : Scratch w.frame (callerOwned s) := by
  rw [callerOwned,h.stack,BitVec.sub_sub]
  exact Scratch.slice w.layout.good (below := 1888) (by decide) k.room

include h in
theorem input : pointInput s = hiSlot w.req c := by
  unfold pointInput
  rw [h.params.1]
  rfl

include h in
theorem exponent : scalarInput s = Crypto.Kzg.G1Fft.scalar w.frame := by
  unfold scalarInput
  rw [h.params.2.1]
  rfl

include h in
theorem output : pointOutput s = mulSlot w.frame := by
  unfold pointOutput
  rw [h.params.2.2 (.inl rfl)]
  rfl

include h in
theorem point : Crypto.BlsG1Neg.Valid (readPoint (view s) (s.regs.get .rdi)) ∧
    onCurve (decode (readPoint (view s) (s.regs.get .rdi))) := by
  rw [h.params.1]
  exact h.input

include h in
theorem represented : pointValue (view s) (s.regs.get .rdi) = coordinates (decode (readPoint (view s) (s.regs.get .rdi))) :=
  (Crypto.BlsG1Double.point_value _ _).trans (Crypto.BlsG1Double.decode_coordinates _ (point h).1).symm

#print axioms space
#print axioms represented
end Session.MultiplyADX

end Crypto.Kzg.G1Fft.X86_64
