import Proofs.BlsG2Affine.RISCVChildBounds
import Proofs.BlsG2Affine.RISCVSquareStage

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow)
open Crypto.BlsFp2Inverse.RISCV64 (range_read poolArea)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_exec)

def shortPool (s : CPU) : Region := regionSlice (poolArea (inverseBase s)) 0 48

theorem short_pool_valid {base : Addr} (c : Invocation base) : (shortPool c.cpu).Valid :=
  regionSlice_valid _ _ _ c.pool.extent (by change 48 ≤ 56; decide)

theorem short_pool_held {base : Addr} (c : Invocation base) (p : Addr)
    (hit : (shortPool c.cpu).Contains p) : constants c.cpu p :=
  .inr (.inr (regionSlice_inside _ _ _ c.pool.extent (by change 48 ≤ 56; decide) p hit))

theorem short_pool_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s) :
    ReadWindow (shortPool c.cpu) s.mem := by
  have aligned : (shortPool c.cpu).base.toNat % 8 = 0 := by
    change (((poolArea (inverseBase c.cpu)).base + 0#64).toNat % 8 = 0)
    rw [BitVec.add_zero]
    exact c.pool.aligned
  exact range_read (short_pool_valid c) aligned
    (fun p held => ctx.canRead p (c.readConstants p (short_pool_held c p held)))

theorem short_pool_match {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s) :
    readLimbs s.mem (shortPool c.cpu).base = Crypto.BlsFpNeg.modulusWords := by
  have agrees : ReadSame s.mem c.cpu.mem (poolArea (inverseBase c.cpu)) :=
    fun p h => ctx.constant p (.inr (.inr h))
  change readLimbs s.mem ((poolArea (inverseBase c.cpu)).base + 0#64) = _
  rw [BitVec.add_zero]
  exact (agrees.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.poolMatch

def childScope (origin : CPU) (result : Operand) (n : Nat) (args : List Operand) : BorrowScope where
  shared p := (scope origin).shared p ∨
    (∃ op ∈ args, (op.area (layout origin)).Contains p)
  exclusive p := (childFrame origin n).Contains p ∨
    ((result).area (layout origin)).Contains p

theorem kept_child {base : Addr} (c : Invocation base) {i : Operand} {n : Nat} {args : List Operand}
    {s t : CPU} (fits : n ≤ 1248)
    (frame : ∀ p, ¬(childScope c.cpu i n args).exclusive p → t.mem.cells p = s.mem.cells p)
    (p : Addr) (stack : ¬(layout c.cpu).child.Contains p)
    (output : ¬((i).area (layout c.cpu)).Contains p) : t.mem.cells p = s.mem.cells p :=
  frame p (fun hit => hit.elim (fun h => stack (child_frame_inside c fits p h)) output)

theorem child_code_view {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Image) {dst : Operand} {n : Nat} {args : List Operand} :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded i.bytes (i.address c.cpu) (view (childScope c.cpu dst n args) s).mem := by
  intro off fits
  change UInt8.ofBitVec ((restrictMem (childScope c.cpu dst n args) s.mem).read8 _) = _
  rw [restricted_read8]
  exact ctx.mapped.code i off fits

theorem child_exec_view {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (i : Image) {dst : Operand} {n : Nat} {args : List Operand} :
    (view (childScope c.cpu dst n args) s).mem.canExec (i.address c.cpu)
      (Crypto.Keccak256.byteLength i.bytes + 2) = true := by
  change (restrictMem (childScope c.cpu dst n args) s.mem).canExec _ _ = true
  have held (offset : Nat) (within : offset < Crypto.Keccak256.byteLength i.bytes + 2) :
      (childScope c.cpu dst n args).protected (i.address c.cpu + BitVec.ofNat 64 offset) :=
    .inl (.inl (.inl ⟨i, caller_region_contains_offset (i.region c.cpu) (c.placement i).window.noWrap offset within⟩))
  rw [restricted_exec held]
  exact ctx.mapped.exec i

theorem operand_alias {origin : CPU} (valid : (layout origin).Valid) (i : Operand) (op : Operand) :
    ((i).area (layout origin)).base = (op.area (layout origin)).base ∨
    ((i).area (layout origin)).Disjoint (op.area (layout origin)) := by
  by_cases eq : i = op
  · exact .inl (congrArg (fun a => (a.area (layout origin)).base) eq)
  · exact .inr (Operand.disjoint valid eq)

end Crypto.BlsG2Affine.RISCV64
