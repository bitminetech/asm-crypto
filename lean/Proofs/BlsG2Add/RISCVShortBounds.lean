import Proofs.BlsG2Add.RISCVContext
import Proofs.BlsG2Double.RISCVShortBounds
import Proofs.BlsFp6Mul.RISCVMulChild

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice child_code)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read8 restricted_exec shifted_read shifted_write
  restore_replay restrict_reads restrict_writes)
open Crypto.RISCV64 (CPU Addr Reg Access Memory memoryEvent)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

def childScope (s : CPU) (site : Stage) : BorrowScope where
  shared := (scopeAt s).protected
  exclusive p := (layout s).spill.Contains p ∨ (workSlot (layout s) site.output).Contains p

def shortFrame (s : CPU) (n : Nat) : Region := slice (layout s).spill (384 - n) n
def shortPool (s : CPU) : Region := slice (constants s) 0 48

theorem short_frame {start curr : CPU} (sp : curr.reg 2#5 = (layout start).work)
    (n : Nat) (small : n ≤ 384) :
    (⟨curr.reg 2#5 - BitVec.ofNat 64 n, n⟩ : Region) = shortFrame start n := by
  rw [sp]
  change (⟨start.reg 2 - 1168#64 - BitVec.ofNat 64 n, n⟩ : Region) =
    ⟨start.reg 2 - 1552#64 + BitVec.ofNat 64 (384 - n), n⟩
  congr 1
  have terms := congrArg (BitVec.ofNat 64) (show 384 - n + n = 384 by omega)
  rw [BitVec.ofNat_add] at terms
  bv_omega

theorem child_valid {base : Addr} (c : Invocation base) : (layout c.cpu).spill.Valid := by
  rw [spill_slice]
  exact slice_valid _ _ _ c.stackValid (by change 1456 ≤ 2624; decide) (by decide)

theorem short_valid {base : Addr} (c : Invocation base) (n : Nat) (small : n ≤ 384) (positive : 0 < n) :
    (shortFrame c.cpu n).Valid :=
  slice_valid _ _ _ (child_valid c) (by change _ ≤ 384; omega) positive

theorem short_inside {base : Addr} (c : Invocation base) (n : Nat) (small : n ≤ 384) (positive : 0 < n)
    (p : Addr) : (shortFrame c.cpu n).Contains p → (layout c.cpu).spill.Contains p :=
  slice_inside _ _ _ (child_valid c) (by change _ ≤ 384; omega) positive p

theorem short_pool_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (shortPool c.cpu).Contains p → (constants c.cpu).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

structure Context (initial curr : CPU) extends Pool initial curr : Prop where
  grants : ∀ a : Access, a.permitted initial.mem = true → a.permitted curr.mem = true

structure Located (initial s : CPU) (stage : Stage) : Prop where
  pc : s.pc = (anchor initial stage.callee).pc
  output : s.reg 10#5 = (workSlot (layout initial) stage.output).base
  first : s.reg 11#5 = (operandRegion (layout initial) stage.left).base
  second : stage.callee ≠ .square → s.reg 12#5 = (operandRegion (layout initial) stage.right).base
  stack : s.reg 2#5 = (layout initial).work
  link : (s.reg 1#5).toNat % 2 = 0

theorem short_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (n : Nat) (small : n ≤ 384) (align : (384 - n) % 8 = 0) : ReadWindow (shortFrame c.cpu n) s.mem :=
  fun o h f => ctx.grants _ (read_slice (entry_windows c).spillRead _ _ align (by change _ ≤ 384; omega) o h f)

theorem short_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s)
    (n : Nat) (small : n ≤ 384) (align : (384 - n) % 8 = 0) : WriteWindow (shortFrame c.cpu n) s.mem :=
  fun o h f => ctx.grants _ (write_slice (entry_windows c).spillWrite _ _ align (by change _ ≤ 384; omega) o h f)

theorem operand_valid {base : Addr} (c : Invocation base) (a : Operand) :
    (operandRegion (layout c.cpu) a).Valid := by
  cases a with
  | first i => exact inputSlot_valid (layout_valid c) false i
  | second i => exact inputSlot_valid (layout_valid c) true i
  | temporary i => exact workSlot_valid (layout_valid c) i

theorem operand_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (a : Operand) :
    ReadWindow (operandRegion (layout c.cpu) a) s.mem :=
  operand_reads ((entry_windows c).transport ctx.grants) a

theorem operand_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (i : Fin 11) :
    WriteWindow (workSlot (layout c.cpu) i) s.mem :=
  result_writes ((entry_windows c).transport ctx.grants) i

theorem operand_pair (l : Layout) (a : Operand) : fp2Region (operandRegion l a).base = operandRegion l a := by
  cases a <;> rfl

theorem operand_alias {base : Addr} (c : Invocation base) (i : Fin 11) (a : Operand) :
    (workSlot (layout c.cpu) i).base = (operandRegion (layout c.cpu) a).base ∨
      (workSlot (layout c.cpu) i).Disjoint (operandRegion (layout c.cpu) a) := by
  cases a with
  | first j =>
    exact .inr (fun p both => (layout_valid c).inputWork false p
      ⟨inputSlot_inside (layout_valid c) false j p both.2, workSlot_inside (layout_valid c) i p both.1⟩)
  | second j =>
    exact .inr (fun p both => (layout_valid c).inputWork true p
      ⟨inputSlot_inside (layout_valid c) true j p both.2, workSlot_inside (layout_valid c) i p both.1⟩)
  | temporary j =>
    by_cases same : i = j
    · subst j
      exact .inl rfl
    · exact .inr (workSlots_disjoint (layout_valid c) i j same)

theorem child_operand {base : Addr} (c : Invocation base) (a : Operand) :
    (layout c.cpu).spill.Disjoint (operandRegion (layout c.cpu) a) := by
  intro p hit
  cases a with
  | first i => exact (layout_valid c).spillInput false p ⟨hit.1, inputSlot_inside (layout_valid c) false i p hit.2⟩
  | second i => exact (layout_valid c).spillInput true p ⟨hit.1, inputSlot_inside (layout_valid c) true i p hit.2⟩
  | temporary i => exact (layout_valid c).spillWork p ⟨hit.1, workSlot_inside (layout_valid c) i p hit.2⟩

theorem held_operand {base : Addr} (c : Invocation base) (stage : Stage) (a : Operand) (p : Addr)
    (hit : (operandRegion (layout c.cpu) a).Contains p) : (childScope c.cpu stage).protected p := by
  apply Or.inl
  cases a with
  | temporary i =>
    exact .inr (.inr (work_inside c p (workSlot_inside (layout_valid c) i p hit)))
  | first i =>
    by_cases output : (pointRegion (layout c.cpu).destination).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr (.inr ⟨⟨false,inputSlot_inside (layout_valid c) false i p hit⟩,output⟩)))
  | second i =>
    by_cases output : (pointRegion (layout c.cpu).destination).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr (.inr ⟨⟨true,inputSlot_inside (layout_valid c) true i p hit⟩,output⟩)))

theorem child_executable {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (site : Stage) (j : Image) :
    (view (childScope c.cpu site) s).mem.canExec (j.addr c.cpu) (Crypto.Keccak256.byteLength j.bytes + 2) = true := by
  rw [view_mem, restricted_exec (fun i fi => .inl ((holds_image c).held j i fi))]
  exact placed.exec j

theorem restore_path {scope : BorrowScope} {start small output : CPU} {events : List (List Access)}
    (path : Path start small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Path start actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | segment image lead _ ih =>
    obtain ⟨mid, head, eq, changes⟩ := restore_replay lead actual seen
    obtain ⟨out, tail, final, remaining⟩ := ih mid eq
    exact ⟨out, .segment image head tail, final, fun p away => (remaining p away).trans (changes p away)⟩

end Crypto.BlsG2Add.RISCV64
