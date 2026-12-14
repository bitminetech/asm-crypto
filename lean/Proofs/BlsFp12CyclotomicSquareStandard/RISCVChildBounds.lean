import Proofs.BlsFp12CyclotomicSquareStandard.RISCVChildReplay
import Proofs.BlsFp6Mul.RISCVOperands
import Proofs.BlsFp2Inverse.RISCVWindows

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow WriteWindow)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp6Mul.RISCV64 (restrict_reads restrict_writes)

def childFrame (s : CPU) (bytes : Nat) : Region :=
  ⟨(layout s).workBase - BitVec.ofNat 64 bytes, bytes⟩

theorem child_frame_slice (s : CPU) {n : Nat} (fit : n ≤ 1248) :
    childFrame s n = regionSlice (layout s).child (1248 - n) n := by
  rw [child_stack]
  change Region.mk _ _ = Region.mk _ _
  have offset : 1248#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (1248 - n) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  have addr (sp : Addr) : sp - BitVec.ofNat 64 n = sp - 1248#64 + BitVec.ofNat 64 (1248 - n) := by
    rw [offset, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact congrArg (fun p => Region.mk p n) (addr (layout s).workBase)

theorem large_child_valid {base : Addr} (c : Invocation base) : (layout c.cpu).child.Valid := by
  change (⟨(frame c.cpu).base, 1248⟩ : Region).Valid
  have valid := frame_valid c
  change (frame c.cpu).base.toNat + 1840 ≤ 2^64 at valid
  change (frame c.cpu).base.toNat + 1248 ≤ 2^64
  omega

theorem child_frame_valid {base : Addr} (c : Invocation base) {n : Nat} (fit : n ≤ 1248) :
    (childFrame c.cpu n).Valid := by
  rw [child_frame_slice c.cpu fit]
  exact regionSlice_valid _ _ _ (large_child_valid c) (by change 1248 - n + n ≤ 1248; omega)

theorem child_frame_inside {base : Addr} (c : Invocation base) {n : Nat} (fit : n ≤ 1248)
    (p : Addr) (hit : (childFrame c.cpu n).Contains p) : (layout c.cpu).child.Contains p := by
  rw [child_frame_slice c.cpu fit] at hit
  exact regionSlice_inside _ _ _ (large_child_valid c) (by change 1248 - n + n ≤ 1248; omega) _ hit

theorem child_frame_aligned {base : Addr} (c : Invocation base) {n : Nat} (fit : n ≤ 1248)
    (div : n % 8 = 0) : (childFrame c.cpu n).base.toNat % 8 = 0 := by
  have endOwn := frame_base_end (c.cpu.reg 2) 592 (by
    have := c.stackAvailable
    change 1840 ≤ _ at this
    omega)
  have workAlign := c.stackAligned
  have work : (layout c.cpu).workBase.toNat % 8 = 0 := by
    change (c.cpu.reg 2 - 592#64).toNat % 8 = 0
    omega
  have endChild := frame_base_end (layout c.cpu).workBase n (by
    have := c.stackAvailable
    change 1840 ≤ _ at this
    change n ≤ (c.cpu.reg 2 - 592#64).toNat
    omega)
  change ((layout c.cpu).workBase - BitVec.ofNat 64 n).toNat % 8 = 0
  omega

theorem child_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    {n : Nat} (fit : n ≤ 1248) (div : n % 8 = 0) : ReadWindow (childFrame c.cpu n) s.mem :=
  range_read (child_frame_valid c fit) (child_frame_aligned c fit div)
    (fun p held => ctx.canRead p (c.readStack p (child_inside c p (child_frame_inside c fit p held))))

theorem child_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    {n : Nat} (fit : n ≤ 1248) (div : n % 8 = 0) : WriteWindow (childFrame c.cpu n) s.mem :=
  range_write (child_frame_valid c fit) (child_frame_aligned c fit div)
    (fun p held => ctx.canWrite p (c.writeStack p (child_inside c p (child_frame_inside c fit p held))))

theorem read_operand {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (op : Operand) : ReadWindow (op.region (layout c.cpu)) s.mem := by
  refine range_read (op.valid (valid_layout c)) (address_aligned c op) ?_
  intro p held
  have inside := op.inside (valid_layout c) held
  apply ctx.canRead
  cases grp : op.group
  · rename_i b
    apply c.readInput b
    change ((layout c.cpu).group (.input b)).Contains p
    rwa [grp] at inside
  · exact c.readStack p (work_inside c p (grp ▸ inside))
  · exact c.readOutput p (by simpa only [outputArea, grp] using inside)

theorem write_operand {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Fin 11) : WriteWindow ((Operand.work i).region (layout c.cpu)) s.mem := by
  refine range_write ((Operand.work i).valid (valid_layout c)) (address_aligned c (.work i)) ?_
  intro p held
  apply ctx.canWrite
  rcases output_exclusive c i p held with out | stack
  · exact c.writeOutput p out
  · exact c.writeStack p stack

theorem arithmetic_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (op : Crypto.BlsFp2MulStandard.Operation) : ReadWindow (arithmeticPool c.cpu op) s.mem :=
  range_read (c.arithmetic op).extent (c.arithmetic op).aligned
    (fun p h => ctx.canRead p (c.readConstants p ⟨op, h⟩))

theorem arithmetic_match {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (op : Crypto.BlsFp2MulStandard.Operation) :
    Crypto.BlsFpMul.RISCV64.readLimbs s.mem (arithmeticPool c.cpu op).base = Crypto.BlsFpNeg.modulusWords := by
  have same : Crypto.BlsFpPow.RISCV64.Standard.ReadSame s.mem c.cpu.mem (arithmeticPool c.cpu op) :=
    fun p h => ctx.constant p ⟨op, h⟩
  exact (same.limbs (c.arithmetic op).extent (by cases op <;> first | (change 48 ≤ 48; decide) | (change 48 ≤ 56; decide))).trans (c.arithmeticMatch op)

theorem arithmetic_inverse {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s) :
    s.mem.read64 ((arithmeticPool c.cpu .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  have same : Crypto.BlsFpPow.RISCV64.Standard.ReadSame s.mem c.cpu.mem (arithmeticPool c.cpu .multiply) :=
    fun p h => ctx.constant p ⟨_, h⟩
  exact (same.word (c.arithmetic .multiply).extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.arithmeticInverse

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
