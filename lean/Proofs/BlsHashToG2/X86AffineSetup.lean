import Proofs.BlsHashToG2.Area
import Proofs.BlsG2Affine.X86Paired
import Proofs.BlsFp2SignBit.X86StandardLinked
import Proofs.BlsFp2Inverse.X86Memory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Affine.X86_64.HashCaller

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsHashToG2 (Area area canonical_point)
open Crypto.BlsG2Double (pointRegion readPoint)
variable [FeatureProfile]
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.X86_64 (byteView)

/-- Stable installation of the child program, constants and access rights. -/
structure Install (base : BitVec 64) (authority : Authority) (cpu : Cpu) : Prop where
  codeLoaded : ∀ i : Image, loaded i.bytes (i.address cpu) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address cpu) (childAuthority authority (scope cpu))
  codeValid : ∀ i : Image, (i.region cpu).Valid
  wx : ∀ p, (childAuthority authority (scope cpu)).executable p → ¬(childAuthority authority (scope cpu)).writable p
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea accelerated (inverseBase cpu)).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool accelerated (inverseBase cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool accelerated (inverseBase cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool accelerated (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool accelerated (inverseBase cpu)).base = modulusWords
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).base.toNat % 8 = 0
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  readInput : Read (inputArea cpu) (childAuthority authority (scope cpu))
  readStack : Read (frame cpu) (childAuthority authority (scope cpu))
  writeStack : Write (frame cpu) (childAuthority authority (scope cpu))
  writeOutput : Write (outputArea cpu) (childAuthority authority (scope cpu))
  readIncoming : Read (incoming cpu) (childAuthority authority (scope cpu))
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ (childAuthority authority (scope cpu)).readable p
  multiplyPoolValid : ∀ op, (multiplyPool cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (multiplyPool cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((multiplyPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (squarePool cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (squarePool cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((squarePool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea accelerated (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Ready (l : Crypto.BlsHashToG2.Layout) (top base : BitVec 64) (authority : Authority) (s : Cpu) : Prop where
  geometry : Area l top 3064 48 248 8 1512
  pc : s.rip = base
  first : s.regs.get .rdi = l.temp
  second : s.regs.get .rsi = savedAt top 248
  stack : (s.regs.get .rsp) = savedAt top 256
  pointValid : Crypto.BlsG2Mul.Canonical (byteView s.mem) l.temp
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  destination : (savedAt top 248).toNat % 8 = 0
  link : canonical (s.mem.readSize .q (incoming s).base) = true
  live : s.ms = none
  incoming : (incoming s).Valid
  install : Install base authority s

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {auth : Authority} {s : Cpu}

namespace Ready

variable (h : Ready l top base auth s)
include h

theorem input : inputArea s = pointRegion l.temp := by
  change (⟨s.regs.get .rdi,288⟩ : Region) = _
  rw [h.first]
  rfl

theorem output : outputArea s = area top 248 := by
  change (⟨s.regs.get .rsi,192⟩ : Region) = _
  rw [h.second]
  rfl

theorem frameEq : frame s = Crypto.HMACSHA256.stackRegion (savedAt top 256) 1512 := by
  change (⟨(s.regs.get .rsp) - 1512#64,1512⟩ : Region) = _
  rw [h.stack]
  rfl

theorem source : l.temp.toNat % 8 = 0 :=
  (h.geometry.room.valid.child h.geometry.fits).pointAligned

theorem srcAlign : (layout s).inputBase.toNat % 8 = 0 := by
  change (s.regs.get .rdi).toNat % 8 = 0
  rw [h.first]
  exact h.source

theorem dstAlign : (layout s).outputBase.toNat % 8 = 0 := by
  change (s.regs.get .rsi).toNat % 8 = 0
  rw [h.second]
  exact h.destination

theorem value : inputPoint s = readPoint (byteView s.mem) l.temp := by
  have zero (p : BitVec 64) : (Crypto.BlsFp6Neg.coefficientRegion p 0).base = p := by
    change p + 0#64 = p
    rw [BitVec.add_zero]
  simp only [inputPoint,inputValue,Crypto.BlsFp6Neg.readFp6,
    Crypto.BlsFp6Neg.gatherFp6,zero,layout,h.first]
  rfl

theorem reduced (i : Fin 3) : Crypto.BlsFp6Mul.reduced (read (layout s) s.mem (.input i)) := by
  have v := h.pointValid i
  rw [← h.first] at v
  simp only [read,Crypto.BlsFp2Inverse.X86_64.limbs_view]
  exact v

noncomputable def invoke (h : Ready l top base auth s) : Invocation base where
  cpu := s
  authority := childAuthority auth (scope s)
  pc := h.pc
  live := h.live
  codeLoaded := h.install.codeLoaded
  codeRights := h.install.codeRights
  codeValid := h.install.codeValid
  permissions := child_scoped _ _
  wx := h.install.wx
  stackAvailable := by rw [show (s.regs.get .rsp) = savedAt top 256 from h.stack]; exact h.geometry.available
  stackAligned := h.aligned
  inputAligned := h.srcAlign
  outputAligned := h.dstAlign
  inputValid := by rw [h.input];exact (h.geometry.room.valid.child h.geometry.fits).point
  outputValid := by rw [h.output];exact h.geometry.valid
  incomingValid := h.incoming
  poolValid := h.install.poolValid
  exponentValid := h.install.exponentValid
  oneValid := h.install.oneValid
  inverseAddValid := h.install.inverseAddValid
  inverseNegateValid := h.install.inverseNegateValid
  inverseAddMatch := h.install.inverseAddMatch
  inverseNegateMatch := h.install.inverseNegateMatch
  poolAligned := h.install.poolAligned
  exponentAligned := h.install.exponentAligned
  inputOutput := by rw [h.input,h.output]; exact h.geometry.input_output
  inputStack := by rw [h.input,h.frameEq]; exact h.geometry.input_stack
  outputStack := by rw [h.output,h.frameEq]; exact h.geometry.output_stack
  separated := h.install.separated
  canonicalTarget := h.install.canonicalTarget
  canonicalLink := h.install.canonicalLink
  returnCanonical := h.link
  readInput := h.install.readInput
  readStack := h.install.readStack
  writeStack := h.install.writeStack
  writeOutput := h.install.writeOutput
  readIncoming := h.install.readIncoming
  readConstants := h.install.readConstants
  multiplyPoolValid := h.install.multiplyPoolValid
  multiplyModulus := h.install.multiplyModulus
  multiplyInverse := h.install.multiplyInverse
  squarePoolValid := h.install.squarePoolValid
  squareModulus := h.install.squareModulus
  squareInverse := h.install.squareInverse
  exponentMatch := h.install.exponentMatch
  oneMatch := h.install.oneMatch
  poolMatch := h.install.poolMatch
  inverseMatch := h.install.inverseMatch
  reduced := h.reduced

end Ready

#print axioms Ready.input
#print axioms Ready.output
#print axioms Ready.frameEq
#print axioms Ready.source
#print axioms Ready.srcAlign
#print axioms Ready.dstAlign
#print axioms Ready.value
#print axioms Ready.reduced

end Crypto.BlsG2Affine.X86_64.HashCaller
