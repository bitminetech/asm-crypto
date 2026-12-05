import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.BlsFp12MulLine.ARMArguments
import Proofs.BlsFp12MulLine.Flow

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fp2Region fullRegion)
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
  pc : curr.pc = base + BitVec.ofInt 64 (site.callee.armDelta)
  output : curr.readReg64 .x0 = site.destination.address (layout start)
  first : curr.readReg64 .x1 = site.firstArg.address (layout start)
  second : ∀ a, site.secondArg = some a → curr.readReg64 .x2 = a.address (layout start)
  stack : curr.sp = (layout start).scratch
  link : (curr.readReg64 .lr).toNat % 4 = 0
  live : curr.status = .Running

theorem child_valid {base : Word} (c : Invocation base) : (layout c.cpu).child.Valid :=
  slice_valid _ _ _ c.stackValid (by change 384 ≤ 1824; decide) (by decide)

theorem child_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 384 ≤ 1824; decide) (by decide) p

theorem read_cover {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Word) (held : (a.cover (layout c.cpu)).Contains p) : s.mem.canRead p 1 = true := by
  apply ctx.readable
  cases a with
  | line i => exact c.readLine p held
  | writable d =>
    cases d with
    | accumulator i => exact c.readState p held
    | scratch i => exact c.readStack p (work_inside c p held)

theorem read_pair {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Word) (held : (fp2Region (a.address (layout c.cpu))).Contains p) :
    s.mem.canRead p 1 = true :=
  read_cover c ctx a p (a.inside (layout_valid c) p held)

theorem read_fp6 {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Fp6Slot) (p : Word) (held : (fullRegion (a.address (layout c.cpu))).Contains p) :
    s.mem.canRead p 1 = true :=
  read_cover c ctx (a.operand 0) p (a.inside (layout_valid c) p held)

theorem write_ok {base : Word} {initial s : Arm64.State} (ctx : Context base initial s)
    (p : Word) (n : Nat) (grant : initial.mem.canWrite p n = true) : s.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ctx.perms]

theorem output_partition {base : Word} (c : Invocation base) (site : Site) (p : Word)
    (held : (site.outputRegion (layout c.cpu)).Contains p) :
    (stack c.cpu).Contains p ∨ (layout c.cpu).stateRegion.Contains p := by
  cases site with
  | fp2 d op =>
    have inside := (Operand.writable d).inside (layout_valid c) p held
    cases d with
    | accumulator _ => exact .inr inside
    | scratch _ => exact .inl (work_inside c p inside)
  | fp6 d op =>
    have inside := d.inside (layout_valid c) p held
    cases d with
    | accumulator _ => exact .inr inside
    | scratch _ => exact .inl (work_inside c p inside)

theorem operation_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (site : Site) (p : Word) (held : (site.outputRegion (layout c.cpu)).Contains p) : s.mem.canWrite p 1 = true :=
  write_ok ctx p 1 ((output_partition c site p held).elim (c.writeStack p) (c.writeState p))

theorem output_code {base : Word} (c : Invocation base) (site : Site) (i : Image) :
    (site.outputRegion (layout c.cpu)).Disjoint (imageRegion base i) := by
  intro p both
  rcases output_partition c site p both.1 with onStack | onState
  · exact c.stackCode i p ⟨onStack, both.2⟩
  · exact c.stateCode i p ⟨onState, both.2⟩

theorem output_constants {base : Word} (c : Invocation base) (site : Site) :
    (site.outputRegion (layout c.cpu)).Disjoint (constants base) := by
  intro p both
  rcases output_partition c site p both.1 with onStack | onState
  · exact c.stackConstants p ⟨onStack, both.2⟩
  · exact c.stateConstants p ⟨onState, both.2⟩

theorem output_squared {base : Word} (c : Invocation base) (site : Site) :
    (site.outputRegion (layout c.cpu)).Disjoint (squared base) := by
  intro p both
  rcases output_partition c site p both.1 with onStack | onState
  · exact c.stackSquared p ⟨onStack, both.2⟩
  · exact c.stateSquared p ⟨onState, both.2⟩

theorem pair_alias {base : Word} (c : Invocation base) (dst : Destination) (a : Operand) :
    dst.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fp2Region (dst.address (layout c.cpu))).Disjoint (fp2Region (a.address (layout c.cpu))) := by
  by_cases eq : Operand.writable dst = a
  · exact .inl (congrArg (Operand.address (layout c.cpu)) eq)
  · exact .inr ((Operand.writable dst).disjoint (layout_valid c) a eq)

theorem pair_aligned {base : Word} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  have atWork : (layout c.cpu).scratch.toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), c.workAligned]
  have plus (p : Word) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (96 * i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a with
  | line i => exact plus _ _ c.lineAligned
  | writable d =>
    cases d with
    | accumulator i => exact plus _ _ c.stateAligned
    | scratch i => exact plus _ _ atWork

end Crypto.BlsFp12MulLine.ARM64
