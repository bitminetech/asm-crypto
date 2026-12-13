import Proofs.BlsG2Affine.RISCVLinked
import Proofs.BlsG2Affine.Canonical
import Proofs.BlsFp2MulStandard.RISCVInvocation
import Proofs.BlsFp2SquareStandard.RISCVInvocation

namespace Crypto.BlsG2Affine.RISCV64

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

def inverseConstants (s : CPU) : Addr → Prop := Crypto.BlsFp2Inverse.RISCV64.constants (inverseBase s)

def multiplyPool (s : CPU) (op : Crypto.BlsFp2MulStandard.Operation) : Region :=
  Crypto.BlsFp2MulStandard.RISCV64.constants (anchor s riscvMultiplyDelta) op

def squarePool (s : CPU) (op : Crypto.BlsFp2SquareStandard.Operation) : Region :=
  Crypto.BlsFp2SquareStandard.RISCV64.constants (anchor s riscvSquareDelta) op

def constants (s : CPU) (p : Addr) : Prop :=
  inverseConstants s p ∨ (∃ op, (multiplyPool s op).Contains p) ∨ (∃ op, (squarePool s op).Contains p)

def scope (s : CPU) : BorrowScope where
  shared p := (∃ image : Image, (image.region s).Contains p) ∨ constants s p ∨ (inputArea s).Contains p
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  mapped : Mapped cpu cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address cpu) cpu.mem
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackAvailable : stackBytes ≤ (cpu.reg 2).toNat
  stackRAM : RAMWindow (frame cpu).base stackBytes
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase cpu))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase cpu))
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase cpu)).base = modulusWords
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase cpu))
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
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
  inputReduced : ∀ i : Fin 3, Crypto.BlsFp6Mul.reduced (read (layout cpu) cpu.mem (.input i))
  ambient : BorrowScope
  ambientIncludes : ∀ p, (scope cpu).protected p → ambient.protected p
  ambientConstantReadOnly : ∀ p, constants cpu p → ¬ambient.exclusive p
  permissions : ScopedPermissions ambient cpu.mem

structure ClosedInvocation (base : Addr) extends Invocation base where
  exactScope : ambient = scope cpu

theorem frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : CPU) : (layout s).region .temporary = regionSlice (frame s) 1248 288 := by
  have address : s.reg 2 - 400#64 = s.reg 2 - 1648#64 + 1248#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 288) address

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : ((layout c.cpu).region .temporary).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1248 + 288 ≤ 1648; decide) p held

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p := by
  have atBase : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1248 := by
    change _ = (⟨(frame c.cpu).base + 0#64, 1248⟩ : Region)
    rw [BitVec.add_zero]
    rfl
  rw [atBase] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1248 ≤ 1648; decide) p held

theorem child_stack (s : CPU) : (layout s).child = ⟨(layout s).workBase - 1248#64, 1248⟩ := by
  change (⟨s.reg 2 - 1648#64, 1248⟩ : Region) = ⟨s.reg 2 - 400#64 - 1248#64, 1248⟩
  rw [BitVec.sub_sub]
  rfl

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.input.extent
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1248 + 288 ≤ 1648; decide)
    · exact c.output.extent
  · intro g h distinct p both
    cases g <;> cases h
    all_goals first
      | exact distinct rfl
      | exact c.inputOutput p both
      | exact c.inputOutput p both.symm
      | exact c.inputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.inputStack p ⟨both.2, work_inside c p both.1⟩
      | exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
  · intro g p both
    cases g
    · exact c.inputStack p ⟨both.2, child_inside c p both.1⟩
    · have first : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1248 := by
        change _ = (⟨(frame c.cpu).base + 0#64, 1248⟩ : Region)
        rw [BitVec.add_zero]
        rfl
      rw [first, work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1248 + 288 ≤ 1648; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

theorem output_exclusive {base : Addr} (c : Invocation base) (op : Operand)
    (writable : op.buffer ≠ .input) (p : Addr)
    (held : (op.area (layout c.cpu)).Contains p) : (scope c.cpu).exclusive p := by
  have whereAt := Operand.inside (valid_layout c) held
  cases which : op.buffer
  · exact (writable which).elim
  · exact .inr (work_inside c p (which ▸ whereAt))
  · exact .inl (by simpa only [outputArea, which] using whereAt)


end Crypto.BlsG2Affine.RISCV64
