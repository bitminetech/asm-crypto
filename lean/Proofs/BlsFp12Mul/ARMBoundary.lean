import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.BlsFp12Mul.ARMArguments

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fullRegion)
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
  output : curr.readReg64 .x0 = site.output.address (layout start)
  first : curr.readReg64 .x1 = (Operation.firstArg site.operation).address (layout start)
  second : ∀ a, Operation.secondArg site.operation = some a → curr.readReg64 .x2 = a.address (layout start)
  stack : curr.sp = (layout start).work
  link : (curr.readReg64 .lr).toNat % 4 = 0
  live : curr.status = .Running

theorem child_valid {base : Word} (c : Invocation base) : (layout c.cpu).child.Valid :=
  slice_valid _ _ _ c.stackValid (by change 1248 ≤ 2496; decide) (by decide)

theorem child_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 1248 ≤ 2496; decide) (by decide) p

theorem child_separate {base : Word} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fullRegion (a.address (layout c.cpu))) := by
  intro p ⟨child, operand⟩
  cases a
  · exact (layout_valid c).childLeft p ⟨child, coefficient_inside c.leftValid _ p operand⟩
  · exact (layout_valid c).childRight p ⟨child, coefficient_inside c.rightValid _ p operand⟩
  · exact (layout_valid c).childWork p ⟨child, BlsFp12Mul.work_inside (layout_valid c) _ p operand⟩

theorem area_read {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Word) (hit : (fullRegion (a.address (layout c.cpu))).Contains p) :
    s.mem.canRead p 1 = true := by
  apply ctx.readable
  cases a
  · exact c.readLeft p (coefficient_inside c.leftValid _ p hit)
  · exact c.readRight p (coefficient_inside c.rightValid _ p hit)
  · exact c.readStack p (work_inside c p (BlsFp12Mul.work_inside (layout_valid c) _ p hit))

theorem write_ok {base : Word} {initial s : Arm64.State} (ctx : Context base initial s)
    (p : Word) (n : Nat) (grant : initial.mem.canWrite p n = true) : s.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ctx.perms]

private theorem result_low_inside {base : Word} (c : Invocation base) (p : Word)
    (hit : (fullRegion (layout c.cpu).result).Contains p) : (whole (layout c.cpu).result).Contains p := by
  have atZero : coefficientAt (layout c.cpu).result 0 = (layout c.cpu).result := by simp [coefficientAt]
  exact coefficient_inside c.resultValid 0 p (atZero.symm ▸ hit)

theorem output_valid {base : Word} (c : Invocation base) (dst : Output) :
    (fullRegion (dst.address (layout c.cpu))).Valid := by
  cases dst with
  | scratch i => exact work_valid (layout_valid c) i
  | low =>
    have atZero : coefficientAt (layout c.cpu).result 0 = (layout c.cpu).result := by simp [coefficientAt]
    change (fullRegion (layout c.cpu).result).Valid
    rw [← atZero]
    exact coefficient_valid c.resultValid 0

theorem output_partition {base : Word} (c : Invocation base) (dst : Output) (p : Word)
    (hit : (fullRegion (dst.address (layout c.cpu))).Contains p) :
    (stack c.cpu).Contains p ∨ (whole (layout c.cpu).result).Contains p := by
  cases dst with
  | scratch i => exact .inl (work_inside c p (BlsFp12Mul.work_inside (layout_valid c) i p hit))
  | low => exact .inr (result_low_inside c p hit)

theorem area_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (dst : Output) (p : Word) (hit : (fullRegion (dst.address (layout c.cpu))).Contains p) :
    s.mem.canWrite p 1 = true := by
  apply write_ok ctx
  exact (output_partition c dst p hit).elim (c.writeStack p) (c.writeResult p)

theorem result_code {base : Word} (c : Invocation base) (dst : Output) (image : Image) :
    (fullRegion (dst.address (layout c.cpu))).Disjoint (imageRegion base image) := by
  intro p h
  rcases output_partition c dst p h.1 with stack | result
  · exact c.stackCode image p ⟨stack, h.2⟩
  · exact c.resultCode image p ⟨result, h.2⟩

theorem result_constants {base : Word} (c : Invocation base) (dst : Output) :
    (fullRegion (dst.address (layout c.cpu))).Disjoint (constants base) := by
  intro p h
  rcases output_partition c dst p h.1 with stack | result
  · exact c.stackConstants p ⟨stack, h.2⟩
  · exact c.resultConstants p ⟨result, h.2⟩

theorem result_squared {base : Word} (c : Invocation base) (dst : Output) :
    (fullRegion (dst.address (layout c.cpu))).Disjoint (squared base) := by
  intro p h
  rcases output_partition c dst p h.1 with stack | result
  · exact c.stackSquared p ⟨stack, h.2⟩
  · exact c.resultSquared p ⟨result, h.2⟩

theorem scratch_alias {base : Word} (c : Invocation base) (i : Fin 4) (a : Operand) :
    workAt (layout c.cpu) i = a.address (layout c.cpu) ∨
      (fullRegion (workAt (layout c.cpu) i)).Disjoint (fullRegion (a.address (layout c.cpu))) := by
  have fitted := layout_valid c
  cases a with
  | left j => exact .inr (fun p h => fitted.workLeft p
      ⟨BlsFp12Mul.work_inside fitted i p h.1, coefficient_inside fitted.left j p h.2⟩)
  | right j => exact .inr (fun p h => fitted.workRight p
      ⟨BlsFp12Mul.work_inside fitted i p h.1, coefficient_inside fitted.right j p h.2⟩)
  | scratch j =>
    by_cases h : i = j
    · exact .inl (congrArg (workAt (layout c.cpu)) h)
    · exact .inr (work_disjoint fitted i j h)

theorem low_scratch_apart {base : Word} (c : Invocation base) (i : Fin 4) :
    (fullRegion (layout c.cpu).result).Disjoint (fullRegion (workAt (layout c.cpu) i)) :=
  fun p h => (layout_valid c).workOut p
    ⟨BlsFp12Mul.work_inside (layout_valid c) i p h.2, result_low_inside c p h.1⟩

theorem area_aligned {base : Word} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  have atWork : (layout c.cpu).work.toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), c.workAligned]
  have plus (p : Word) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (288 * i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.leftAligned
  · exact plus _ _ c.rightAligned
  · exact plus _ _ atWork

end Crypto.BlsFp12Mul.ARM64
