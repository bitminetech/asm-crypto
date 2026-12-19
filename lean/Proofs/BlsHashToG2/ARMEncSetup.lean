import Proofs.BlsHashToG2.Chunk
import Proofs.BlsFpToBytes.ARMStandardEqual
import Proofs.BlsFp12Mul.ARMView

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFpToBytes.ARM64.StandardCall.HashCaller

open Arm64 (State)
open Crypto.BlsFpToBytes.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem writeWords_canRead writeWords_canWrite writeWords_outside
  read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.BlsHashToG2 (Area area chunk chunk_aligned chunk_valid fieldAt)
open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsFp12Mul.ARM64 (view view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

noncomputable def clip (base : BitVec 64) (s : Arm64.State) := view (scope base s) s

structure Install (base : BitVec 64) (cpu : Arm64.State) : Prop where
  image : (codeImage base).CodeLoaded cpu.mem
  canonicalImage : (Crypto.BlsFpCanonical.ARM64.StandardCall.codeImage (canonicalBase base)).CodeLoaded cpu.mem
  multiplyImage : (Crypto.BlsFpMul.ARM64.StandardPublic.program (Crypto.BlsFpCanonical.ARM64.StandardCall.multiplyBase (canonicalBase base))).CodeLoaded cpu.mem
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  canonicalValid : (canonicalRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackCanonical : (stackRegion cpu).Disjoint (canonicalRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCanonical : (outputRegion cpu).Disjoint (canonicalRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constantsMatch : readWords cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 48#64) = BitVec.ofNat 64 negInverse

structure Ready (l : Crypto.BlsHashToG2.Layout) (top base : BitVec 64) (i : Fin 4) (s : Arm64.State) : Prop where
  geometry : Area l top 3296 96 288 0 320
  pc : s.pc = base
  first : s.readReg64 .x0 = (chunk (savedAt top 288) i).base
  second : s.readReg64 .x1 = (chunk l.output i).base
  sp : s.sp = savedAt top 288
  valid : Crypto.BlsFpNeg.Valid (fieldAt s.mem (savedAt top 288) i)
  address : (savedAt top 288).toNat % 8 = 0
  aligned : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running
  install : Install base (clip base s)

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {i : Fin 4} {s : Arm64.State}

namespace Ready

variable (h : Ready l top base i s)
include h

theorem input : inputRegion (clip base s) = chunk (savedAt top 288) i := by
  change (⟨s.readReg64 .x0,48⟩ : Region) = _
  rw [h.first]
  rfl

theorem output : outputRegion (clip base s) = chunk l.output i := by
  change (⟨s.readReg64 .x1,48⟩ : Region) = _
  rw [h.second]
  rfl

theorem wide : stackRegion (clip base s) = Crypto.HMACSHA256.stackRegion (savedAt top 288) 320 := by
  change (⟨s.sp - 320#64,320⟩ : Region) = _
  rw [h.sp]
  rfl

theorem reduced : (readWords (clip base s).mem (inputRegion (clip base s)).base).value < modulus := by
  have valid := h.valid
  unfold Crypto.BlsFpNeg.Valid fieldAt at valid
  rw [Crypto.BlsFpNeg.ofLE_words] at valid
  rw [h.input]
  simp only [clip,view_mem,readWords,restricted_read64]
  exact valid

noncomputable def invoke (h : Ready l top base i s) : Invocation base where
  cpu := (clip base s)
  live := h.live
  pc := h.pc
  image := h.install.image
  canonicalImage := h.install.canonicalImage
  multiplyImage := h.install.multiplyImage
  returnAligned := h.link
  stackAligned := h.aligned
  outputAligned := by rw [h.output];exact chunk_aligned h.geometry.room.valid.outputAligned _
  inputAligned := by rw [h.input];exact chunk_aligned h.address _
  constantAligned := h.install.constantAligned
  codeValid := h.install.codeValid
  canonicalValid := h.install.canonicalValid
  multiplyValid := h.install.multiplyValid
  constantsValid := h.install.constantsValid
  stackValid := by rw [h.wide];exact h.geometry.stack_width
  inputValid := by rw [h.input]; exact chunk_valid h.geometry.valid _
  outputValid := by rw [h.output];exact chunk_valid h.geometry.room.valid.output _
  stackCode := h.install.stackCode
  stackCanonical := h.install.stackCanonical
  stackMultiply := h.install.stackMultiply
  stackConstants := h.install.stackConstants
  stackInput := by rw [h.input,h.wide];exact h.geometry.chunk_stack i
  stackOutput := by rw [h.output,h.wide];exact h.geometry.separate i
  outputCode := h.install.outputCode
  outputCanonical := h.install.outputCanonical
  outputMultiply := h.install.outputMultiply
  outputConstants := h.install.outputConstants
  readInput := h.install.readInput
  readConstants := h.install.readConstants
  readStack := h.install.readStack
  writeStack := h.install.writeStack
  writeOutput := h.install.writeOutput
  outputInput := by rw [h.input,h.output];exact h.geometry.disjoint i
  inputCanonical := h.reduced
  constantsMatch := h.install.constantsMatch
  inverseMatch := h.install.inverseMatch

end Ready

#print axioms Ready.input
#print axioms Ready.output
#print axioms Ready.wide
#print axioms Ready.reduced

end Crypto.BlsFpToBytes.ARM64.StandardCall.HashCaller
