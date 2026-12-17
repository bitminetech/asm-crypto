import Proofs.BlsG1Add.ARMStandardAmbient
import Proofs.KzgG1Lincomb.ARMScalarService
import Proofs.KzgG1Lincomb.AddBuffers

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add.Standard.ARM64
open Crypto.BlsG1Add.ARM64 (layout)

namespace Session.Add
variable {w : Session} {s t : State} {b : Bool} {op : Site} {c : Cursor}

def address (w : Session) := receiver w.base .sum

structure Code (rom : Region → Prop) (base : Address) (cpu : State) : Prop where
  text : ∀ r, rom (imageRegion base r)
  pools : ∀ q, rom (constantPool base q)
  one : rom (onePool base)
  code : ImagesLoaded base cpu
  readPool : ∀ op p, (constantPool base op).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  modulusMatches : ∀ op, readWords cpu.mem (constantPool base op).base = modulusWords
  oneMatches : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  inverseMatches : cpu.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  alignedCode : base.toNat % 4 = 0

def Loaded (k : Storage w) := ∀ (b : Bool) (s : State), SameImage k.rom (w.entry b) s →
  s.pc = address w → Code k.rom (address w) s

variable (k : Storage w) (h : w.Incoming b op c s) (g : Addition op)
include h g in
theorem pc_eq : s.pc = address w := by
  rw [h.site]
  unfold Addition at g
  unfold address receiver delta
  rw [if_neg g]
  rfl

include h g in
theorem buffers : AddBuffers w.req w.frame (view s) (Crypto.BlsG1Add.ARM64.layout s) :=
  g.regions h.operands h.input h.params.1 h.params.2.1 (h.params.2.2 g.third)

include h k in
theorem space : Scratch w.frame (stackRegion s) := by
  rw [stackRegion,h.stack]
  exact FrameFit.slice w.layout.good (below := 1424) (by decide) (Nat.le_trans (by decide) k.room)

def prepareCall (k : Storage w) (h : w.Incoming b op c s) (g : Addition op)
    (im : Code k.rom (address w) s) : Crypto.BlsG1Add.Standard.ARM64.Ambient.Call (address w) where
  cpu := s
  pc := pc_eq h g
  codeValid := fun r => (k.fixed _ (im.text r)).valid
  poolValid := fun q => (k.fixed _ (im.pools q)).valid
  oneValid := (k.fixed _ im.one).valid
  stackValid := (space k h).valid
  sourceValid := fun side => ((buffers h g).input side).valid
  outputValid := (buffers h g).output.valid
  disjoint := (buffers h g).separate
  stackSource := fun side => ((buffers h g).input side).avoid (space k h)
  stackOutput := (buffers h g).output.avoid (space k h)
  stackPool := fun q => k.below (im.pools q) (space k h)
  stackOne := k.below im.one (space k h)
  stackCode := fun r => k.below (im.text r) (space k h)
  outPool := fun q => k.safe (im.pools q) (buffers h g).output
  outOne := k.safe im.one (buffers h g).output
  outCode := fun r => k.safe (im.text r) (buffers h g).output
  alignedSource := fun side => ((buffers h g).input side).aligned
  alignedOutput := (buffers h g).output.aligned
  canonical := (buffers h g).canonical
  curveFirst := ((buffers h g).points false).2
  curveSecond := ((buffers h g).points true).2
  code := im.code
  readPool := im.readPool
  readOne := im.readOne
  modulusMatches := im.modulusMatches
  oneMatches := im.oneMatches
  inverseMatches := im.inverseMatches
  alignedCode := im.alignedCode
  live := h.live
  aligned := beq_iff_eq.mpr (Crypto.Kzg.BatchInverse.ARM64.mask_of_aligned _ h.aligned)
  alignedReturn := h.returned k
  readSource := fun side => fun p hp => h.active.ready.read p (((buffers h g).input side).readable p hp)
  readStack := fun p hp => h.active.ready.read p (.inr (w.layout.child p ((space k h).inside p hp)))
  writeStack := fun p hp => h.active.ready.write p (.inr (w.layout.child p ((space k h).inside p hp)))
  writeOutput := fun p hp => h.active.ready.write p ((buffers h g).output.writable p hp)

#print axioms prepareCall
end Session.Add

end Crypto.Kzg.G1Lincomb.ARM64
