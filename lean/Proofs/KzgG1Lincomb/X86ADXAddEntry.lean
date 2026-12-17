import Proofs.BlsG1Add.X86ADXAmbient
import Proofs.KzgG1Lincomb.X86ScalarService
import Proofs.KzgG1Lincomb.AddBuffers

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add.Standard.X86_64.ADX
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)

namespace Session.AddADX
variable {w : Session} {s t : Cpu} {b : Bool} {op : Site} {c : Cursor}

def address (w : Session) := receiver w.adx w.base .sum

structure Code (rom : Region → Prop) (base : Address) (authority : Authority) (cpu : Cpu) : Prop where
  text : ∀ r, rom (imageRegion base r)
  pools : ∀ q, rom (poolRegion base q)
  one : rom (oneRegion base)
  code : ∀ r : Crypto.BlsG1Add.Standard.X86_64.ADX.Image, loaded r.bytes (r.address base) cpu
  codeExecutable : ∀ (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Image) j, j < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j)
  readPool : ∀ op, CanRead (poolRegion base op) authority
  readOne : CanRead (oneRegion base) authority
  calleeCanonical : ∀ stage ∈ stages, canonical (callee base stage) = true
  resumeCanonical : ∀ offset ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls, canonical (resume base offset) = true
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384 % modulus
  doubleCanonical : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.double.address base) = true
  selectorCanonical : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.selector.address base) = true
  doubleResume : canonical (resume base 792) = true
  selectorResume : canonical (resume base 806) = true
  modulusMatches : ∀ op, readWords (byteView cpu.mem) (poolRegion base op).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def Loaded (k : Storage w) := (w.adx = true → ∀ (b : Bool) (s : Cpu), SameImage k.rom (w.entry b) s →
  s.rip = address w → Code k.rom (address w) (w.auth b) s)

variable (k : Storage w) (h : w.Incoming b op c s) (g : Addition op)
include h g in
theorem pc_eq : s.rip = address w := by
  rw [h.site]
  unfold Addition at g
  unfold address receiver delta
  rw [if_neg g]
  rfl

include h g in
theorem buffers : AddBuffers w.req w.frame (view s) (Crypto.BlsG1Add.X86_64.layout s) :=
  g.regions h.operands h.input h.params.1 h.params.2.1 (h.params.2.2 g.third)

include h k in
theorem space : Scratch w.frame (stackRegion s) := by
  rw [stackRegion,h.stack,BitVec.sub_sub]
  exact FrameFit.slice w.layout.good (below := 1392) (by decide) (Nat.le_trans (by decide) k.room)

include h k in
theorem ra : Scratch w.frame (linkRegion s) := by
  rw [linkRegion,h.stack]
  exact FrameFit.link w.layout.good (Nat.le_trans (by decide) k.room)

include h k in
theorem link_sep : (stackRegion s).Disjoint (linkRegion s) := by
  rw [stackRegion,linkRegion,h.stack,BitVec.sub_sub,show 8#64 + 1384#64 = 1392#64 by decide]
  have room := k.room.trans w.layout.good.low_room
  have := w.frame.low.isLt
  intro p hp
  simp only [Region.Contains,BitVec.toNat_sub,BitVec.toNat_ofNat] at hp
  omega

def prepareCall (k : Storage w) (h : w.Incoming b op c s) (g : Addition op)
    (im : Code k.rom (address w) (w.auth b) s) : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Call (address w) where
  cpu := s
  pc := pc_eq h g
  codeExtent := fun r => (k.fixed _ (im.text r)).valid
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
  canonicalInput := (buffers h g).canonical
  curveFirst := ((buffers h g).points false).2
  curveSecond := ((buffers h g).points true).2
  code := im.code
  codeExecutable := im.codeExecutable
  readPool := im.readPool
  readOne := im.readOne
  calleeCanonical := im.calleeCanonical
  resumeCanonical := im.resumeCanonical
  oneMatches := im.oneMatches
  doubleCanonical := im.doubleCanonical
  selectorCanonical := im.selectorCanonical
  doubleResume := im.doubleResume
  selectorResume := im.selectorResume
  modulusMatches := im.modulusMatches
  inverseMatches := im.inverseMatches
  live := h.live
  authority := w.auth b
  alignedStack := h.aligned
  returnCanonical := h.returned
  linkValid := (ra k h).valid
  stackLink := link_sep k h
  outLink := flip_disjoint ((buffers h g).output.avoid (ra k h))
  readLink := fun p hp => h.active.ready.read p (.inr (w.layout.child p ((ra k h).inside p hp)))
  readSource := fun side => fun p hp => h.active.ready.read p (((buffers h g).input side).readable p hp)
  readStack := fun p hp => h.active.ready.read p (.inr (w.layout.child p ((space k h).inside p hp)))
  writeStack := fun p hp => h.active.ready.write p (.inr (w.layout.child p ((space k h).inside p hp)))
  writeOutput := fun p hp => h.active.ready.write p ((buffers h g).output.writable p hp)

#print axioms prepareCall
end Session.AddADX

end Crypto.Kzg.G1Lincomb.X86_64
