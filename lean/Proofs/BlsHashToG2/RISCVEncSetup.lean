import Proofs.BlsHashToG2.Chunk
import Proofs.BlsFpToBytes.RISCVStandardEqual
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller

open Crypto.BlsFpToBytes.Standard
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.BlsHashToG2 (Area area chunk chunk_aligned chunk_valid fieldAt)
open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

noncomputable def clip (base : BitVec 64) (s : CPU) := view (scope base s) s

structure Install (base : BitVec 64) (cpu : CPU) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  constantsValid : (constantsRegion base).Valid
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantsRegion base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Ready (l : Crypto.BlsHashToG2.Layout) (top base : BitVec 64) (i : Fin 4) (s : CPU) : Prop where
  geometry : Area l top 3392 112 304 0 400
  pc : s.pc = base
  first : s.reg 10 = (chunk (savedAt top 304) i).base
  second : s.reg 11 = (chunk l.output i).base
  sp : (s.reg 2) = savedAt top 304
  valid : Crypto.BlsFpNeg.Valid (fieldAt s.mem (savedAt top 304) i)
  address : (savedAt top 304).toNat % 8 = 0
  aligned : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  install : Install base (clip base s)

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {i : Fin 4} {s : CPU}

namespace Ready

variable (h : Ready l top base i s)
include h

theorem input : inputRegion (clip base s) = chunk (savedAt top 304) i := by
  change (⟨s.reg 10,48⟩ : Region) = _
  rw [h.first]
  rfl

theorem output : outputRegion (clip base s) = chunk l.output i := by
  change (⟨s.reg 11,48⟩ : Region) = _
  rw [h.second]
  rfl

theorem wide : stackRegion (clip base s) = Crypto.HMACSHA256.stackRegion (savedAt top 304) 400 := by
  change (⟨(s.reg 2) - 400#64,400⟩ : Region) = _
  rw [h.sp]
  rfl

theorem reduced : (readLimbs (clip base s).mem (inputRegion (clip base s)).base).value < modulus := by
  have valid := h.valid
  unfold Crypto.BlsFpNeg.Valid fieldAt at valid
  rw [Crypto.BlsFpNeg.ofLE_words] at valid
  rw [h.input]
  simp only [clip,view_mem,readLimbs,restricted_read64]
  exact valid

noncomputable def invoke (h : Ready l top base i s) : Invocation base where
  cpu := (clip base s)
  pc := h.pc
  images := h.install.images
  imageValid := h.install.imageValid
  executable := h.install.executable
  imageAlign := h.install.imageAlign
  stackAlign := h.aligned
  returnAlign := h.link
  inputAlign := by rw [h.input];exact chunk_aligned h.address _
  constantsAlign := h.install.constantsAlign
  stackRoom := by change 400 ≤ (s.reg 2).toNat;rw [h.sp];exact h.geometry.available
  stackValid := by rw [h.wide];exact h.geometry.stack_width
  inputValid := by rw [h.input]; exact chunk_valid h.geometry.valid _
  outputValid := by rw [h.output];exact chunk_valid h.geometry.room.valid.output _
  constantsValid := h.install.constantsValid
  stackInput := by rw [h.input,h.wide];exact h.geometry.chunk_stack i
  stackOutput := by rw [h.output,h.wide];exact h.geometry.separate i
  outputInput := by rw [h.input,h.output];exact h.geometry.disjoint i
  scopeSeparated := h.install.scopeSeparated
  readInput := h.install.readInput
  readConstants := h.install.readConstants
  readStack := h.install.readStack
  writeStack := h.install.writeStack
  writeOutput := h.install.writeOutput
  inputCanonical := h.reduced
  constants := h.install.constants
  inverse := h.install.inverse

end Ready

#print axioms Ready.input
#print axioms Ready.output
#print axioms Ready.wide
#print axioms Ready.reduced

end Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller
