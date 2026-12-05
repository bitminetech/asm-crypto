import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.BlsFp6Mul.ARMArguments
import Proofs.BlsFp6Mul.ARMLeafMul

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fullRegion fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Kzg.FrMul (pack)

structure Loaded (base : Word) (s : Arm64.State) : Prop where
  images : ∀ image, (Image.program image base).CodeLoaded s.mem

structure Context (base : Word) (initial curr : Arm64.State) : Prop where
  perms : ∀ p, curr.mem.perm p = initial.mem.perm p
  readable : ∀ p n, initial.mem.canRead p n = true → curr.mem.canRead p n = true
  modulus : pack (Crypto.BlsFp2Mul.ARM64.readWords curr.mem (constants base).base 6) = BlsFpNeg.modulus
  inverse : curr.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  square : pack (Crypto.BlsFp2Mul.ARM64.readWords curr.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus

theorem initial_context {base : Word} (c : Invocation base) : Context base c.cpu c.cpu :=
  ⟨fun _ => rfl, fun _ _ h => h, c.modulusValue, c.inverseValue, c.squareValue⟩

structure Located (base : Word) (start curr : Arm64.State) (site : Site) : Prop where
  pc : curr.pc = base + BitVec.ofInt 64 site.operation.callee.armDelta
  output : curr.readReg64 .x0 = workAddress (layout start) site.output
  first : curr.readReg64 .x1 = (Operation.firstArg site.operation).resolve (layout start)
  second : ∀ a, Operation.secondArg site.operation = some a → curr.readReg64 .x2 = a.resolve (layout start)
  stack : curr.sp = (layout start).work
  link : (curr.readReg64 .lr).toNat % 4 = 0
  live : curr.status = .Running

theorem child_valid {base : Word} (c : Invocation base) : (layout c.cpu).child.Valid :=
  slice_valid _ _ _ c.stackValid (by change 384 ≤ 1248; decide) (by decide)

theorem child_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 384 ≤ 1248; decide) (by decide) p

theorem child_separate {base : Word} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fp2Region (a.resolve (layout c.cpu))) := by
  intro p ⟨child, operand⟩
  have inside := operand_inside (layout_valid c) a p operand
  cases a
  · exact (layout_valid c).childLeft p ⟨child, inside⟩
  · exact (layout_valid c).childRight p ⟨child, inside⟩
  · exact (layout_valid c).childWork p ⟨child, inside⟩

theorem area_read {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Word) (hit : (fp2Region (a.resolve (layout c.cpu))).Contains p) :
    s.mem.canRead p 1 = true := by
  have inside := operand_inside (layout_valid c) a p hit
  apply ctx.readable
  cases a
  · exact c.readLeft p inside
  · exact c.readRight p inside
  · exact c.readStack p (work_inside c p inside)

theorem write_ok {base : Word} {initial s : Arm64.State} (ctx : Context base initial s)
    (p : Word) (n : Nat) (grant : initial.mem.canWrite p n = true) : s.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ctx.perms]

theorem area_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (i : Fin 8) (p : Word) (hit : (fp2Region (workAddress (layout c.cpu) i)).Contains p) :
    s.mem.canWrite p 1 = true :=
  write_ok ctx p 1 (c.writeStack p (work_inside c p (operand_inside (layout_valid c) (.scratch i) p hit)))

theorem result_code {base : Word} (c : Invocation base) (i : Fin 8) (image : Image) :
    (fp2Region (workAddress (layout c.cpu) i)).Disjoint (imageRegion base image) :=
  fun p both => c.stackCode image p
    ⟨work_inside c p (operand_inside (layout_valid c) (.scratch i) p both.1), both.2⟩

theorem result_constants {base : Word} (c : Invocation base) (i : Fin 8) :
    (fp2Region (workAddress (layout c.cpu) i)).Disjoint (constants base) :=
  fun p both => c.stackConstants p
    ⟨work_inside c p (operand_inside (layout_valid c) (.scratch i) p both.1), both.2⟩

theorem result_squared {base : Word} (c : Invocation base) (i : Fin 8) :
    (fp2Region (workAddress (layout c.cpu) i)).Disjoint (squared base) :=
  fun p both => c.stackSquared p
    ⟨work_inside c p (operand_inside (layout_valid c) (.scratch i) p both.1), both.2⟩

theorem area_alias {base : Word} (c : Invocation base) (i : Fin 8) (a : Operand) :
    workAddress (layout c.cpu) i = a.resolve (layout c.cpu) ∨
      (fp2Region (workAddress (layout c.cpu) i)).Disjoint (fp2Region (a.resolve (layout c.cpu))) := by
  cases a with
  | left j =>
    exact Or.inr (fun p both => (layout_valid c).workLeft p
      ⟨operand_inside (layout_valid c) (.scratch i) p both.1, operand_inside (layout_valid c) (.left j) p both.2⟩)
  | right j =>
    exact Or.inr (fun p both => (layout_valid c).workRight p
      ⟨operand_inside (layout_valid c) (.scratch i) p both.1, operand_inside (layout_valid c) (.right j) p both.2⟩)
  | scratch j =>
    by_cases h : i = j
    · exact Or.inl (congrArg (workAddress (layout c.cpu)) h)
    · exact Or.inr (work_disjoint (layout_valid c) i j h)

theorem area_aligned {base : Word} (c : Invocation base) (a : Operand) :
    (a.resolve (layout c.cpu)).toNat % 8 = 0 := by
  have atWork : (layout c.cpu).work.toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), c.workAligned]
  have plus (p : Word) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (96 * i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.leftAligned
  · exact plus _ _ c.rightAligned
  · exact plus _ _ atWork

theorem child_allocated {base : Word} (c : Invocation base) {curr : Arm64.State}
    (atWork : curr.sp = (layout c.cpu).work) :
    Crypto.BlsFp2Mul.ARM64.stackRegion curr = (layout c.cpu).child := by
  unfold Crypto.BlsFp2Mul.ARM64.stackRegion Crypto.BlsFp2Mul.ARM64.allocated
    Crypto.BlsFp2Mul.ARM64.frameBytes
  rw [atWork]
  have eq : c.cpu.sp - 864#64 - 384#64 = c.cpu.sp - 1248#64 := by bv_omega
  simp [layout, slice, stack, eq]

theorem child_alignment {base : Word} (c : Invocation base) {curr : Arm64.State}
    (atWork : curr.sp = (layout c.cpu).work) :
    Crypto.BlsFp2Mul.ARM64.allocated curr &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change (curr.sp - 384#64).toNat % 16 = 0
  rw [atWork, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  rw [show (384#64).toNat = 384 by decide, Nat.add_mod, c.workAligned]

end Crypto.BlsFp6Mul.ARM64
