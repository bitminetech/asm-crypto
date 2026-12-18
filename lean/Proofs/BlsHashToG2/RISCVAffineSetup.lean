import Proofs.BlsHashToG2.Area
import Proofs.BlsG2Affine.RISCVPaired

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Affine.RISCV64.HashCaller

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsHashToG2 (Area area canonical_point)
open Crypto.BlsG2Double (pointRegion readPoint)


/-- Stable installation of the child program, constants and access rights. -/
structure Install (base : BitVec 64) (ambient : BorrowScope) (cpu : CPU) : Prop where
  mapped : Mapped cpu cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address cpu) cpu.mem
  stackRAM : RAMWindow (frame cpu).base stackBytes
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu))
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu)).base = modulusWords
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu))
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants cpu p → cpu.mem.canRead p 1 = true
  multiplyPoolWindow : ∀ op, Window (multiplyPool cpu op)
  multiplyModulus : ∀ op, readLimbs cpu.mem (multiplyPool cpu op).base = modulusWords
  multiplyInverse : cpu.mem.read64 ((multiplyPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (squarePool cpu op)
  squareModulus : ∀ op, readLimbs cpu.mem (squarePool cpu op).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  ambientIncludes : ∀ p, (scope cpu).protected p → ambient.protected p
  ambientConstantReadOnly : ∀ p, constants cpu p → ¬ambient.exclusive p
  permissions : ScopedPermissions ambient cpu.mem

  inputRAM : RAMWindow (inputArea cpu).base 288
  outputRAM : RAMWindow (outputArea cpu).base 192

structure Ready (l : Crypto.BlsHashToG2.Layout) (top base : BitVec 64) (ambient : BorrowScope) (s : CPU) : Prop where
  geometry : Area l top 3392 112 304 0 1648
  pc : s.pc = base
  first : s.reg 10 = l.temp
  second : s.reg 11 = savedAt top 304
  stack : (s.reg 2) = savedAt top 304
  canonical : Crypto.BlsG2Mul.Canonical s.mem l.temp
  aligned : (s.reg 2).toNat % 16 = 0
  destination : (savedAt top 304).toNat % 8 = 0
  link : (s.reg 1).toNat % 2 = 0
  install : Install base ambient s

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {ambient : BorrowScope} {s : CPU}

namespace Ready

variable (h : Ready l top base ambient s)
include h

theorem input : inputArea s = pointRegion l.temp := by
  change (⟨s.reg 10,288⟩ : Region) = _
  rw [h.first]
  rfl

theorem output : outputArea s = area top 304 := by
  change (⟨s.reg 11,192⟩ : Region) = _
  rw [h.second]
  rfl

theorem frameEq : frame s = Crypto.HMACSHA256.stackRegion (savedAt top 304) 1648 := by
  change (⟨(s.reg 2) - 1648#64,1648⟩ : Region) = _
  rw [h.stack]
  rfl

theorem source : l.temp.toNat % 8 = 0 :=
  (h.geometry.room.valid.child h.geometry.fits).pointAligned

theorem srcAlign : (layout s).inputBase.toNat % 8 = 0 := by
  change (s.reg 10).toNat % 8 = 0
  rw [h.first]
  exact h.source

theorem dstAlign : (layout s).outputBase.toNat % 8 = 0 := by
  change (s.reg 11).toNat % 8 = 0
  rw [h.second]
  exact h.destination

theorem value : inputPoint s = readPoint s.mem l.temp := by
  have zero (p : BitVec 64) : (Crypto.BlsFp6Neg.coefficientRegion p 0).base = p := by
    change p + 0#64 = p
    rw [BitVec.add_zero]
  simp only [inputPoint,inputValue,Crypto.BlsFp6Neg.readFp6,
    Crypto.BlsFp6Neg.gatherFp6,zero,layout,h.first]
  rfl

theorem reduced (i : Fin 3) : Crypto.BlsFp6Mul.reduced (read (layout s) s.mem (.input i)) := by
  have v := h.canonical i
  rw [← h.first] at v
  unfold read
  exact v

noncomputable def invoke (h : Ready l top base ambient s) : Invocation base where
  cpu := s
  pc := h.pc
  mapped := h.install.mapped
  placement := h.install.placement
  returnAligned := h.link
  stackAligned := h.aligned
  stackAvailable := by rw [show (s.reg 2) = savedAt top 304 from h.stack]; exact h.geometry.available
  stackRAM := h.install.stackRAM
  input := by rw [h.input]; exact ⟨(h.geometry.room.valid.child h.geometry.fits).point,h.source,by have k := h.install.inputRAM;rw [h.input] at k;exact k⟩
  output := by rw [h.output];exact ⟨h.geometry.valid,h.destination,by have k := h.install.outputRAM;rw [h.output] at k; exact k⟩
  exponent := h.install.exponent
  pool := h.install.pool
  inverseAdd := h.install.inverseAdd
  inverseNegate := h.install.inverseNegate
  inverseAddMatch := h.install.inverseAddMatch
  inverseNegateMatch := h.install.inverseNegateMatch
  one := h.install.one
  inputOutput := by rw [h.input,h.output]; exact h.geometry.input_output
  inputStack := by rw [h.input,h.frameEq]; exact h.geometry.input_stack
  outputStack := by rw [h.output,h.frameEq]; exact h.geometry.output_stack
  separated := h.install.separated
  readInput := h.install.readInput
  writeOutput := h.install.writeOutput
  readStack := h.install.readStack
  writeStack := h.install.writeStack
  readConstants := h.install.readConstants
  multiplyPoolWindow := h.install.multiplyPoolWindow
  multiplyModulus := h.install.multiplyModulus
  multiplyInverse := h.install.multiplyInverse
  squarePoolWindow := h.install.squarePoolWindow
  squareModulus := h.install.squareModulus
  squareInverse := h.install.squareInverse
  exponentMatch := h.install.exponentMatch
  oneMatch := h.install.oneMatch
  poolMatch := h.install.poolMatch
  inverseMatch := h.install.inverseMatch
  inputReduced := h.reduced
  ambient := ambient
  ambientIncludes := h.install.ambientIncludes
  ambientConstantReadOnly := h.install.ambientConstantReadOnly
  permissions := h.install.permissions

end Ready

#print axioms Ready.input
#print axioms Ready.output
#print axioms Ready.frameEq
#print axioms Ready.source
#print axioms Ready.srcAlign
#print axioms Ready.dstAlign
#print axioms Ready.value
#print axioms Ready.reduced

end Crypto.BlsG2Affine.RISCV64.HashCaller
