import Proofs.BlsG1Double.RISCVStandardResources

set_option autoImplicit false

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (Addr CPU Memory Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice)

structure Windows (l : Layout) (pool : Region) (m : Memory) : Prop where
  source : ReadWindow (pointRegion l.source) m
  workRead : ReadWindow (workRegion l) m
  workWrite : WriteWindow (workRegion l) m
  spillRead : ReadWindow l.spill m
  spillWrite : WriteWindow l.spill m
  table : ReadWindow pool m

private theorem read_slice {m : Memory} {region : Region} (reads : ReadWindow region m)
    (offset width : Nat) (aligned : offset % 8 = 0) (fits : offset + width  ≤  region.bytes) :
    ReadWindow (slice region offset width) m := by
  intro i good bound
  change (Access.read (region.base+BitVec.ofNat 64 offset+BitVec.ofNat 64 i) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact reads (offset + i) (by omega) (by change i + 8  ≤  width at bound; omega)

private theorem write_slice {m : Memory} {region : Region} (writes : WriteWindow region m)
    (offset width : Nat) (aligned : offset % 8 = 0) (fits : offset + width  ≤  region.bytes) :
    WriteWindow (slice region offset width) m := by
  intro i good bound
  change (Access.write (region.base+BitVec.ofNat 64 offset+BitVec.ofNat 64 i) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact writes (offset + i) (by omega) (by change i + 8  ≤  width at bound; omega)

theorem entry_windows {base : Addr} (c : Invocation base) (op : Operation) : Windows (layout c.cpu) (poolRegion c.cpu op) c.cpu.mem := by
  refine ⟨c.readSource, ?_, ?_, ?_, ?_, c.readPool op⟩
  · rw [work_slice]
    exact read_slice c.readStack 80 480 (by decide) (by change 560 ≤ 672; decide)
  · rw [work_slice]
    exact write_slice c.writeStack 80 480 (by decide) (by change 560 ≤ 672; decide)
  · rw [spill_slice]
    exact read_slice c.readStack 0 80 (by decide) (by change 80 ≤ 672; decide)
  · rw [spill_slice]
    exact write_slice c.writeStack 0 80 (by decide) (by change 80 ≤ 672; decide)

theorem operand_reads {l : Layout} {pool : Region} {m : Memory} (allowed : Windows l pool m) (a : Operand) :
    ReadWindow (a.region l) m := by
  cases a with
  | input i =>
    exact read_slice allowed.source (48 * i.val) 48 (by omega)
      (by change _ ≤ 144; have := i.isLt; omega)
  | temporary i =>
    exact read_slice allowed.workRead (48 * i.val) 48 (by omega)
      (by change _ ≤ 480; have := i.isLt; omega)

theorem result_writes {l : Layout} {pool : Region} {m : Memory} (allowed : Windows l pool m) (i : Fin 10) :
    WriteWindow (workSlot l i) m :=
  write_slice allowed.workWrite (48 * i.val) 48 (by omega) (by change _ ≤ 480; have := i.isLt; omega)

theorem Windows.transport {l : Layout} {pool : Region} {m n : Memory} (w : Windows l pool m)
    (same : ∀ a : Access, a.permitted m = true → a.permitted n = true) : Windows l pool n := by
  exact ⟨fun i h k => same _ (w.source i h k),
    fun i h k => same _ (w.workRead i h k),
    fun i h k => same _ (w.workWrite i h k),
    fun i h k => same _ (w.spillRead i h k),
    fun i h k => same _ (w.spillWrite i h k),
    fun i h k => same _ (w.table i h k)⟩

end Crypto.BlsG1Double.Standard.RISCV64
