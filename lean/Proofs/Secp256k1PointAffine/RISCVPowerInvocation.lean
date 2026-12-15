import Proofs.Secp256k1PointAffine.RISCVPower
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view_mem restrictMem restrictPerm restricted_scope
  restricted_read8 restricted_read64 restricted_exec)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModPow (encodeMont)
open Crypto.Secp256k1.ModPow.RISCV64 (Invocation Writable Readable scopeAt codeRegion stack input exponentInput
  configuration destination initialModulus initialInverse initialBase initialOne)

set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

abbrev powerImages (base : Addr) := Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)

structure PowerReady (base : Addr) (s : CPU) : Prop where
  pc : s.pc = powerBase base
  code : Loaded (powerImages base) s.mem
  codeExtent : ∀ r, (codeRegion (powerBase base) r).Valid
  codeAligned : ∀ r, ((powerImages base).address r).toNat % 2 = 0
  codeExecutable : ∀ r, s.mem.canExec (codeRegion (powerBase base) r).base (codeRegion (powerBase base) r).bytes = true
  stackAvailable : 240 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  source : Readable s.mem (input s)
  exponent : Readable s.mem (exponentInput s)
  table : Readable s.mem (configuration s)
  target : Writable s.mem (destination s)
  stackRead : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  targetInput : (destination s).Disjoint (input s)
  targetExp : (destination s).Disjoint (exponentInput s)
  targetConfig : (destination s).Disjoint (configuration s)
  stackInput : (stack s).Disjoint (input s)
  stackExponent : (stack s).Disjoint (exponentInput s)
  stackConfig : (stack s).Disjoint (configuration s)
  stackTarget : (stack s).Disjoint (destination s)
  modulo : Modulus (initialModulus s) (initialInverse s)
  reduced : initialBase s < initialModulus s
  one : initialOne s = encodeMont (initialModulus s) 1

private theorem readOnly_view (sc : BorrowScope) (m : Memory) (p : Addr)
    (old : ((m.perm p).w && !(m.perm p).x) = false) :
    (((restrictMem sc m).perm p).w && !((restrictMem sc m).perm p).x) = false := by
  by_cases inScope : sc.protected p
  all_goals cases cell : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, cell, inScope, Arm64.Perm.rwx]
  | some value =>
    rcases value with ⟨permissions, byte⟩
    cases permissions with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, cell, inScope, Arm64.Perm.rwx]
    | some permission =>
      obtain ⟨r, w, x, flag⟩ := permission
      cases w <;> cases x <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, cell, inScope, Arm64.Perm.rwx] at old ⊢

private theorem code_view {base : Addr} {s : CPU} (h : PowerReady base s) :
    Loaded (powerImages base) (powerView base s).mem := by
  refine ⟨?_, ?_⟩
  · intro r i hi
    have actual := h.code.bytes r i hi
    change UInt8.ofBitVec ((restrictMem (scopeAt (powerBase base) s) s.mem).read8 _) = _
    rw [restricted_read8]
    exact actual
  · intro r i hi
    exact readOnly_view _ _ _ (h.code.readOnly r i hi)

private theorem operand_read {base : Addr} {s : CPU} {p : Addr}
    (h : (input s).Contains p ∨ (exponentInput s).Contains p ∨ (configuration s).Contains p) :
    (scopeAt (powerBase base) s).protected p := by
  exact .inl (.inr h)

noncomputable def PowerReady.invocation {base : Addr} {s : CPU} (h : PowerReady base s) : Invocation (powerBase base) where
  cpu := powerView base s
  pc := h.pc
  code := code_view h
  codeExtent := h.codeExtent
  codeAligned := h.codeAligned
  codeExecutable := fun r => by
    apply Eq.trans (restricted_exec ?_) (h.codeExecutable r)
    intro i inside
    exact .inl (.inl ⟨r, caller_region_contains_offset _ (h.codeExtent r) i inside⟩)
  stackAvailable := h.stackAvailable
  stackAligned := h.stackAligned
  returnAligned := h.returnAligned
  source := ⟨h.source.extent, h.source.aligned, fun p hit => restrict_byte_read (operand_read (.inl hit)) (h.source.bytes p hit)⟩
  exponent := ⟨h.exponent.extent, h.exponent.aligned,
    fun p hit => restrict_byte_read (operand_read (.inr (.inl hit))) (h.exponent.bytes p hit)⟩
  table := ⟨h.table.extent, h.table.aligned,
    fun p hit => restrict_byte_read (operand_read (.inr (.inr hit))) (h.table.bytes p hit)⟩
  target := ⟨h.target.extent, h.target.aligned, fun p hit => restrict_byte_write (.inr hit) (h.target.bytes p hit)⟩
  stackRead := fun p hit => restrict_byte_read (.inr (.inl hit)) (h.stackRead p hit)
  stackWrite := fun p hit => restrict_byte_write (.inl hit) (h.stackWrite p hit)
  targetInput := h.targetInput
  targetExp := h.targetExp
  targetConfig := h.targetConfig
  stackInput := h.stackInput
  stackExponent := h.stackExponent
  stackConfig := h.stackConfig
  stackTarget := h.stackTarget
  operands := by simpa only [initialModulus, initialInverse, configuration, powerView, view_mem,
    Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using h.modulo
  reduced := by simpa only [initialBase, initialModulus, configuration, input, powerView, view_mem,
    Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using h.reduced
  one := by simpa only [initialOne, initialModulus, configuration, powerView, view_mem,
    Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using h.one
  permissions := restricted_scope _ _

end Crypto.Secp256k1.PointAffine.RISCV64
