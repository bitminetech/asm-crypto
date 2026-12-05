import Proofs.BlsFp6Mul.RISCVMulChild

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory memoryEvent)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

def childScope (s : CPU) (site : Site) : BorrowScope where
  shared := (parameters s).protected
  exclusive p := (layout s).child.Contains p ∨ (fp2Region (workAddress (layout s) site.output)).Contains p

def shortFrame (s : CPU) (n : Nat) : Region := slice (layout s).child (384 - n) n
def shortPool (s : CPU) : Region := slice (constants s) 0 48

theorem short_frame {start curr : CPU} (sp : curr.reg 2#5 = (layout start).work)
    (n : Nat) (small : n ≤ 384) :
    (⟨curr.reg 2#5 - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n := by
  rw [sp]
  change (⟨start.reg 2 - 880#64 - BitVec.ofNat 64 n, n⟩ : Region) =
    ⟨start.reg 2 - 1264#64 + BitVec.ofNat 64 (384 - n), n⟩
  congr 1
  have terms := congrArg (BitVec.ofNat 64) (show 384 - n + n = 384 by omega)
  rw [BitVec.ofNat_add] at terms
  bv_omega

theorem child_valid {base : Addr} (c : Invocation base) : (layout c.cpu).child.Valid := by
  rw [child_slice]
  exact slice_valid _ _ _ c.stackValid (by change 384 ≤ 1264; decide) (by decide)

theorem short_valid {base : Addr} (c : Invocation base) (n : Nat) (small : n ≤ 384) (positive : 0 < n) :
    (shortFrame c.cpu n).Valid :=
  slice_valid _ _ _ (child_valid c) (by change _ ≤ 384; omega) positive

theorem short_inside {base : Addr} (c : Invocation base) (n : Nat) (small : n ≤ 384) (positive : 0 < n)
    (p : Addr) : (shortFrame c.cpu n).Contains p → (layout c.cpu).child.Contains p :=
  slice_inside _ _ _ (child_valid c) (by change _ ≤ 384; omega) positive p

theorem short_pool_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (shortPool c.cpu).Contains p → (constants c.cpu).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

theorem short_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (n : Nat) (small : n ≤ 384) (align : (384 - n) % 8 = 0) : ReadWindow (shortFrame c.cpu n) s.mem := by
  have child : ReadWindow (layout c.cpu).child c.cpu.mem := by
    rw [child_slice]
    exact shifted_read c.readStack 0 384 (by decide) (by change 384 ≤ 1264; decide)
  exact fun o h f => ctx.grants _ (shifted_read child _ _ align (by change _ ≤ 384; omega) o h f)


theorem short_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (n : Nat) (small : n ≤ 384) (align : (384 - n) % 8 = 0) : WriteWindow (shortFrame c.cpu n) s.mem := by
  have child : WriteWindow (layout c.cpu).child c.cpu.mem := by
    rw [child_slice]
    exact shifted_write c.writeStack 0 384 (by decide) (by change 384 ≤ 1264; decide)
  exact fun o h f => ctx.grants _ (shifted_write child _ _ align (by change _ ≤ 384; omega) o h f)

theorem held_operand {base : Addr} (c : Invocation base) (site : Site) (a : Operand) (p : Addr)
    (hit : (fp2Region (a.resolve (layout c.cpu))).Contains p) : (childScope c.cpu site).protected p := by
  apply Or.inl
  have outer := operand_inside (valid_layout c) a p hit
  cases a with
  | scratch i => exact .inr (.inr (work_inside c p outer))
  | left i =>
    by_cases result : (BlsFp6Neg.fullRegion (layout c.cpu).result).Contains p
    · exact .inr (.inl result)
    · exact .inl (.inr (.inr ⟨.inl outer, result⟩))
  | right i =>
    by_cases result : (BlsFp6Neg.fullRegion (layout c.cpu).result).Contains p
    · exact .inr (.inl result)
    · exact .inl (.inr (.inr ⟨.inr outer, result⟩))

theorem child_code {scope : BorrowScope} {s : CPU} {base : Addr} {bytes : List (Array UInt8)}
    (image : Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base s.mem) :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base (view scope s).mem := by
  intro i h
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (base + BitVec.ofNat 64 i)) = _
  rw [restricted_read8]
  exact image i h

theorem child_executable {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (site : Site) (j : Image) :
    (view (childScope c.cpu site) s).mem.canExec (j.addr c.cpu) (Crypto.Keccak256.byteLength j.bytes + 2) = true := by
  rw [view_mem, restricted_exec (fun i fi => .inl ((code_held c).held j i fi))]
  exact placed.exec j

theorem representative_words (x : BlsFp2Add.Coefficients) :
    BlsFp6MulV.representative x.bytes = x.values := by
  simp only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
    BlsFp2Add.Coefficients.values, BlsFpNeg.ofLE_words]

end Crypto.BlsFp6Mul.RISCV64
