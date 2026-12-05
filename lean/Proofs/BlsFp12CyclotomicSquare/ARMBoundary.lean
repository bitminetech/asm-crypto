import Proofs.BlsFp12CyclotomicSquare.ARMArguments
import Proofs.BlsFp12CyclotomicSquare.ARMFlow
import Proofs.BlsFp12Mul.ARMReadability
import Proofs.HMACSHA256.RISCV64ShaEntry

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice_valid)
open Crypto.Kzg.FrMul (pack)

structure Loaded (base : Word) (s : Arm64.State) : Prop where
  images : ∀ image, (Image.program base image).CodeLoaded s.mem

structure Context (base : Word) (initial curr : Arm64.State) : Prop where
  perms : ∀ p, curr.mem.perm p = initial.mem.perm p
  readable : ∀ p n, initial.mem.canRead p n = true → curr.mem.canRead p n = true
  modulus : pack (BlsFp2Mul.ARM64.readWords curr.mem (constants base).base 6) = BlsFpNeg.modulus
  inverse : curr.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  square : pack (BlsFp2Mul.ARM64.readWords curr.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus

theorem initial_context {base : Word} (c : Invocation base) : Context base c.cpu c.cpu :=
  ⟨fun _ => rfl, fun _ _ h => h, c.modulusValue, c.inverseValue, c.squareValue⟩

structure Located (base : Word) (start curr : Arm64.State) (site : Site) : Prop where
  pc : curr.pc = base + BitVec.ofInt 64 (site.operation.callee.armDelta)
  output : curr.readReg64 .x0 = site.destination.address (layout start)
  first : curr.readReg64 .x1 = site.operation.first.address (layout start)
  second : ∀ a, site.operation.second = some a → curr.readReg64 .x2 = a.address (layout start)
  stack : curr.sp = (layout start).work
  link : (curr.readReg64 .lr).toNat % 4 = 0
  live : curr.status = .Running

theorem child_valid {base : Word} (c : Invocation base) : (layout c.cpu).child.Valid :=
  slice_valid _ _ _ c.stackValid (by change 384 ≤ 1248; decide) (by decide)

theorem read_pair {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Word) (held : (fp2Region (a.address (layout c.cpu))).Contains p) :
    s.mem.canRead p 1 = true := by
  rw [a.fp2Region_address] at held
  have cover := a.inside (layout_valid c) p held
  apply ctx.readable
  cases a
  · exact c.readInput p cover
  · exact c.readStack p (work_inside c p cover)

theorem write_ok {base : Word} {initial s : Arm64.State} (ctx : Context base initial s)
    (p : Word) (n : Nat) (grant : initial.mem.canWrite p n = true) : s.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ctx.perms]

theorem output_partition {base : Word} (c : Invocation base) (d : Destination) (p : Word)
    (held : (fp2Region (d.address (layout c.cpu))).Contains p) :
    (stack c.cpu).Contains p ∨ (layout c.cpu).resultRegion.Contains p := by
  rw [d.fp2Region_address] at held
  have cover := d.inside (layout_valid c) p held
  cases d
  · exact .inr cover
  · exact .inl (work_inside c p cover)

theorem operation_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (d : Destination) (p : Word) (held : (fp2Region (d.address (layout c.cpu))).Contains p) :
    s.mem.canWrite p 1 = true :=
  write_ok ctx p 1 ((output_partition c d p held).elim (c.writeStack p) (c.writeResult p))

theorem output_code {base : Word} (c : Invocation base) (d : Destination) (i : Image) :
    (fp2Region (d.address (layout c.cpu))).Disjoint (imageRegion base i) := by
  intro p both
  rcases output_partition c d p both.1 with onStack | onResult
  · exact c.stackCode i p ⟨onStack, both.2⟩
  · exact c.resultCode i p ⟨onResult, both.2⟩

theorem output_constants {base : Word} (c : Invocation base) (d : Destination) :
    (fp2Region (d.address (layout c.cpu))).Disjoint (constants base) := by
  intro p both
  rcases output_partition c d p both.1 with onStack | onResult
  · exact c.stackConstants p ⟨onStack, both.2⟩
  · exact c.resultConstants p ⟨onResult, both.2⟩

theorem output_squared {base : Word} (c : Invocation base) (d : Destination) :
    (fp2Region (d.address (layout c.cpu))).Disjoint (squared base) := by
  intro p both
  rcases output_partition c d p both.1 with onStack | onResult
  · exact c.stackSquared p ⟨onStack, both.2⟩
  · exact c.resultSquared p ⟨onResult, both.2⟩

theorem pair_alias {base : Word} (c : Invocation base) (d : Destination) (a : Operand) :
    d.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fp2Region (d.address (layout c.cpu))).Disjoint (fp2Region (a.address (layout c.cpu))) := by
  rw [a.fp2Region_address, d.fp2Region_address]
  exact d.same_or_apart (layout_valid c) a

private theorem plus_slot (p : Word) (i : Nat) (aligned : p.toNat % 8 = 0) :
    (p + BitVec.ofNat 64 (96 * i)).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
  omega

private theorem work_aligned {base : Word} (c : Invocation base) :
    (layout c.cpu).work.toNat % 8 = 0 := by
  rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), c.workAligned]

theorem pair_aligned {base : Word} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  cases a
  · exact plus_slot _ _ c.inputAligned
  · exact plus_slot _ _ (work_aligned c)

theorem output_aligned {base : Word} (c : Invocation base) (d : Destination) :
    (d.address (layout c.cpu)).toNat % 8 = 0 := by
  cases d
  · exact plus_slot _ _ c.resultAligned
  · exact plus_slot _ _ (work_aligned c)

end Crypto.BlsFp12CyclotomicSquare.ARM64
