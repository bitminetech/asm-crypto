import Proofs.BlsFp6SubStandard.RISCVResources
import Proofs.BlsFp6NegStandard.RISCVOuter
import Proofs.BlsFp6MulVStandard.RISCVPrepare
import Proofs.BlsFp6MulStandard.RISCVInvocation
import Proofs.BlsFp12Inverse.RISCVLinked
import Proofs.BlsFp12Inverse.Flow
import Proofs.BlsFp6Inverse.RISCVInvocation
import Proofs.BlsFp6Mul.RISCVInvocation

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

def nested (s : CPU) : CPU := anchor s riscvInverseDelta
def product (s : CPU) := anchor s riscvMulDelta

inductive LocalPool where
  | negate | subtract | rotate (hi : Bool)

def localPool (s : CPU) : LocalPool → Region
  | .negate => BlsFp6NegStandard.RISCV64.constants (anchor s riscvNegDelta)
  | .subtract => BlsFp6SubStandard.RISCV64.constants (anchor s riscvSubDelta)
  | .rotate hi => BlsFp2MulNrStandard.RISCV64.constants (rotateAnchor s) hi

def arithmeticPool (s : CPU) (inv : Bool) :=
  if inv then BlsFp6Inverse.RISCV64.arithmeticPool (nested s)
  else BlsFp6MulStandard.RISCV64.arithmeticPool (product s)

def constants (s : CPU) (p : Addr) : Prop :=
  BlsFp6Inverse.RISCV64.constants (nested s) p ∨
  BlsFp6MulStandard.RISCV64.constants (product s) p ∨ ∃ op, (localPool s op).Contains p

def inputArea (s : CPU) : Region := (layout s).region .input
def outputArea (s : CPU) : Region := (layout s).region .result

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
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  addPool : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  negPool : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  arithmetic : ∀ inv op, Window (arithmeticPool cpu inv op)
  arithmeticMatch : ∀ inv op, readLimbs cpu.mem (arithmeticPool cpu inv op).base = modulusWords
  arithmeticInverse : ∀ inv, cpu.mem.read64 ((arithmeticPool cpu inv .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localWindow : ∀ op, Window (localPool cpu op)
  localMatch : ∀ op, readLimbs cpu.mem (localPool cpu op).base = modulusWords
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants cpu p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  negMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputCanonical : ∀ i : Fin 2, (coefficients (layout cpu) cpu.mem .input i).canonical
  ambient : BorrowScope
  ambientIncludes : ∀ p, (scope cpu).protected p → ambient.protected p
  ambientConstantReadOnly : ∀ p, constants cpu p → ¬ambient.exclusive p
  permissions : ScopedPermissions ambient cpu.mem

structure ClosedInvocation (base : Addr) extends Invocation base where
  exactScope : ambient = scope cpu

theorem frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : CPU) : (layout s).region .scratch = regionSlice (frame s) 1840 576 := by
  have address : s.reg 2 - 688#64 = s.reg 2 - 2528#64 + 1840#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 576) address

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : ((layout c.cpu).region .scratch).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1840 + 576 ≤ 2528; decide) p held

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr)
    (held : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p := by
  have atBase : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1840 := by
    change _ = (⟨(frame c.cpu).base + 0#64, 1840⟩ : Region)
    rw [BitVec.add_zero]
    rfl
  rw [atBase] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1840 ≤ 2528; decide) p held

theorem child_stack (s : CPU) : (layout s).child = ⟨((layout s).base .scratch) - 1840#64, 1840⟩ := by
  change (⟨s.reg 2 - 2528#64, 1840⟩ : Region) = ⟨s.reg 2 - 688#64 - 1840#64, 1840⟩
  rw [BitVec.sub_sub]
  rfl

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.input.extent
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1840 + 576 ≤ 2528; decide)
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
    · have first : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1840 := by
        change _ = (⟨(frame c.cpu).base + 0#64, 1840⟩ : Region)
        rw [BitVec.add_zero]
        rfl
      rw [first, work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1840 + 576 ≤ 2528; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

theorem output_exclusive {base : Addr} (c : Invocation base) (d : Destination) (p : Addr)
    (held : ((layout c.cpu).field d.group d.index).Contains p) : (scope c.cpu).exclusive p := by
  have whereAt := field_inside (valid_layout c) d.group d.index p held
  cases d with
  | result _ => exact .inl whereAt
  | scratch _ => exact .inr (work_inside c p whereAt)

end Crypto.BlsFp12Inverse.RISCV64
