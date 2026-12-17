import Proofs.BlsG1Mul.RISCVStandardAmbient
import Proofs.KzgG1Fft.RISCVAddService

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.BlsG1Double (pointRegion pointValue readPoint onCurve decode coordinates)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint residue)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsFp12Conjugate (slice_inside)

namespace Session.Multiply
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}

def address (w : Session) := receiver w.base .mul

structure DoubleText (rom : Region → Prop) (s : CPU) : Prop where
  code : ∀ r, rom (Crypto.BlsG1Double.Standard.RISCV64.extent s r)
  pool : ∀ q, rom (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s q)
  placed : Crypto.BlsG1Double.Standard.RISCV64.Placed s s
  readPool : ∀ op, Crypto.BlsG1Double.Standard.RISCV64.ReadWindow (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s op) s.mem
  modulusMatches : ∀ op, readWords s.mem (Crypto.BlsG1Double.Standard.RISCV64.poolRegion s op).base = modulusWords
  inverseMatches : s.mem.read64 ((Crypto.BlsG1Double.Standard.RISCV64.poolRegion s .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure AddText (rom : Region → Prop) (s : CPU) : Prop where
  code : ∀ r, rom (Crypto.BlsG1Add.Standard.RISCV64.extent s r)
  pool : ∀ q, rom (Crypto.BlsG1Add.Standard.RISCV64.poolRegion s q)
  one : rom (Crypto.BlsG1Add.Standard.RISCV64.oneRegion s)
  placed : Crypto.BlsG1Add.Standard.RISCV64.Placed s s
  readPool : ∀ op, Crypto.BlsG1Add.Standard.RISCV64.ReadWindow (Crypto.BlsG1Add.Standard.RISCV64.poolRegion s op) s.mem
  readOne : Crypto.BlsG1Add.Standard.RISCV64.ReadWindow (Crypto.BlsG1Add.Standard.RISCV64.oneRegion s) s.mem
  oneMatches : (readWords s.mem (Crypto.BlsG1Add.Standard.RISCV64.oneRegion s).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords s.mem (Crypto.BlsG1Add.Standard.RISCV64.poolRegion s op).base = modulusWords
  inverseMatches : s.mem.read64 ((Crypto.BlsG1Add.Standard.RISCV64.poolRegion s .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Code (rom : Region → Prop) (base : Address) (s : CPU) : Prop where
  loaded : Crypto.RISCV64.Linked.Loaded (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s.mem
  grants : ImageGrants s s
  literal : rom (entryLiteral s)
  aligned : (entryLiteral s).base.toNat % 8 = 0
  readable : Readable s.mem (entryLiteral s)
  infinity : InfinityModelLoaded s.mem (entryLiteral s).base
  double : DoubleText rom (doubleAnchor s (Crypto.BlsG1Mul.Standard.RISCV64.prepared s))
  add : AddText rom (addAnchor s (Crypto.BlsG1Mul.Standard.RISCV64.prepared s))

def Loaded (k : Storage w) := ∀ (b : Bool) (s : CPU), SameImage k.rom (w.entry b) s →
  s.pc = address w → Code k.rom (address w) s

variable (k : Storage w) (h : w.Incoming b .mul c s)

include h k in
theorem space : Scratch w.frame (entryStack s) := by
  rw [entryStack,h.stack]
  exact Scratch.slice w.layout.good (below := 2048) (by decide) k.room

include h in
theorem input : pointRegion (s.reg 10#5) = hiSlot w.req c := by

  rw [h.params.1]
  rfl

include h in
theorem exponent : (⟨s.reg 11#5,32⟩ : Region) = Crypto.Kzg.G1Fft.scalar w.frame := by

  rw [h.params.2.1]
  rfl

include h in
theorem output : pointRegion (s.reg 12#5) = mulSlot w.frame := by

  rw [h.params.2.2 (.inl rfl)]
  rfl

include h in
theorem point : Crypto.BlsG1Neg.Valid (readPoint (view s) (s.reg 10#5)) ∧
    onCurve (decode (readPoint (view s) (s.reg 10#5))) := by
  rw [h.params.1]
  exact h.input

include h in
theorem represented : pointValue (view s) (s.reg 10#5) = coordinates (decode (readPoint (view s) (s.reg 10#5))) :=
  (Crypto.BlsG1Double.point_value _ _).trans (Crypto.BlsG1Double.decode_coordinates _ (point h).1).symm

#print axioms space
#print axioms represented
end Session.Multiply

end Crypto.Kzg.G1Fft.RISCV64
