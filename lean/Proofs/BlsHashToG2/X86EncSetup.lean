import Proofs.BlsHashToG2.Chunk
import Proofs.BlsFpToBytes.X86StandardEqual
import Proofs.BlsFp2SignBit.X86StandardLinked
import Proofs.BlsFp2Inverse.X86Memory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFpToBytes.X86_64.StandardCall.HashCaller

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack locals nestedEntry)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsHashToG2 (Area area chunk chunk_aligned chunk_valid fieldAt)
open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.X86_64 (byteView)

structure Install (base : BitVec 64) (auth : Authority) (cpu : Cpu) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  imageValid : ∀ r, (imageRegion base r).Valid
  constantsValid : (constantsRegion base).Valid
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ (childAuthority auth (scope base cpu)).executable p
  codeReadOnly : ∀ p, (childAuthority auth (scope base cpu)).executable p → ¬(childAuthority auth (scope base cpu)).writable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ (childAuthority auth (scope base cpu)).readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ (childAuthority auth (scope base cpu)).readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ (childAuthority auth (scope base cpu)).readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ (childAuthority auth (scope base cpu)).writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ (childAuthority auth (scope base cpu)).writable p
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Ready (l : Crypto.BlsHashToG2.Layout) (top base : BitVec 64) (auth : Authority) (i : Fin 4) (s : Cpu) : Prop where
  geometry : Area l top 3064 48 248 8 280
  pc : s.rip = base
  first : s.regs.get .rdi = (chunk (savedAt top 248) i).base
  second : s.regs.get .rsi = (chunk l.output i).base
  sp : (s.regs.get .rsp) = savedAt top 256
  valid : Crypto.BlsFpNeg.Valid (fieldAt (byteView s.mem) (savedAt top 248) i)
  address : (savedAt top 248).toNat % 8 = 0
  aligned : (stack s).toNat % 16 = 8
  link : canonical (s.mem.readSize .q (stack s)) = true
  live : s.ms = none
  install : Install base auth s

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {auth : Authority} {i : Fin 4} {s : Cpu}

namespace Ready

variable (h : Ready l top base auth i s)
include h

theorem input : inputRegion s = chunk (savedAt top 248) i := by
  change (⟨s.regs.get .rdi,48⟩ : Region) = _
  rw [h.first]
  rfl

theorem output : outputRegion s = chunk l.output i := by
  change (⟨s.regs.get .rsi,48⟩ : Region) = _
  rw [h.second]
  rfl

theorem wide : wideStack s = Crypto.HMACSHA256.stackRegion (savedAt top 248) 288 := by
  change (⟨(s.regs.get .rsp) - 280#64,288⟩ : Region) = _
  rw [h.sp]
  simp only [Crypto.HMACSHA256.stackRegion,savedAt,BitVec.sub_sub]
  rfl

theorem reduced : (readLimbs s.mem (inputRegion s).base).value < modulus := by
  have valid := h.valid
  unfold Crypto.BlsFpNeg.Valid fieldAt at valid
  rw [Crypto.BlsFpNeg.ofLE_words] at valid
  rw [h.input]
  rw [limbs_view]
  exact valid

noncomputable def invoke (h : Ready l top base auth i s) : Invocation base where
  cpu := s
  authority := childAuthority auth (scope base s)
  pc := h.pc
  live := h.live
  images := h.install.images
  stackAlign := h.aligned
  inputAlign := by rw [h.input];exact chunk_aligned h.address _
  outputAlign := by rw [h.output];exact chunk_aligned h.geometry.room.valid.outputAligned _
  constantAlign := h.install.constantAlign
  stackValid := by rw [h.wide];exact h.geometry.stack_width
  imageValid := h.install.imageValid
  inputValid := by rw [h.input]; exact chunk_valid h.geometry.valid _
  outputValid := by rw [h.output];exact chunk_valid h.geometry.room.valid.output _
  constantsValid := h.install.constantsValid
  stackInput := by rw [h.input,h.wide];exact h.geometry.chunk_stack i
  stackOutput := by rw [h.output,h.wide];exact h.geometry.separate i
  stackConstants := h.install.stackConstants
  stackImages := h.install.stackImages
  outputImages := h.install.outputImages
  outputInput := by rw [h.input,h.output];exact h.geometry.disjoint i
  outputConstants := h.install.outputConstants
  imageRights := h.install.imageRights
  codeReadOnly := h.install.codeReadOnly
  readInput := h.install.readInput
  readConstants := h.install.readConstants
  readStack := h.install.readStack
  writeStack := h.install.writeStack
  writeOutput := h.install.writeOutput
  returnCanonical := h.link
  inputCanonical := h.reduced
  modulusImage := h.install.modulusImage
  inverseImage := h.install.inverseImage
  permissions := child_scoped _ _

end Ready

#print axioms Ready.input
#print axioms Ready.output
#print axioms Ready.wide
#print axioms Ready.reduced

end Crypto.BlsFpToBytes.X86_64.StandardCall.HashCaller
