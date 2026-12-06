import Proofs.BlsG2Double.RISCVResources

set_option autoImplicit false

namespace Crypto.BlsG2Double.RISCV64

open Crypto.BlsG1Double (Operand)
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

theorem read_slice {m : Memory} {region : Region} (reads : ReadWindow region m)
    (offset width : Nat) (aligned : offset % 8 = 0) (fits : offset + width  ≤  region.bytes) :
    ReadWindow (slice region offset width) m := by
  intro i good bound
  change (Access.read (region.base+BitVec.ofNat 64 offset+BitVec.ofNat 64 i) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact reads (offset + i) (by omega) (by change i + 8  ≤  width at bound; omega)

theorem write_slice {m : Memory} {region : Region} (writes : WriteWindow region m)
    (offset width : Nat) (aligned : offset % 8 = 0) (fits : offset + width  ≤  region.bytes) :
    WriteWindow (slice region offset width) m := by
  intro i good bound
  change (Access.write (region.base+BitVec.ofNat 64 offset+BitVec.ofNat 64 i) .double).permitted m = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact writes (offset + i) (by omega) (by change i + 8  ≤  width at bound; omega)

theorem entry_windows {base : Addr} (c : Invocation base) : Windows (layout c.cpu) (poolRegion c.cpu) c.cpu.mem := by
  refine ⟨c.readSource, ?_, ?_, ?_, ?_, c.readPool⟩
  · rw [work_slice]
    exact read_slice c.readStack 384 960 (by decide) (by change 1344 ≤ 1456; decide)
  · rw [work_slice]
    exact write_slice c.writeStack 384 960 (by decide) (by change 1344 ≤ 1456; decide)
  · rw [spill_slice]
    exact read_slice c.readStack 0 384 (by decide) (by change 384 ≤ 1456; decide)
  · rw [spill_slice]
    exact write_slice c.writeStack 0 384 (by decide) (by change 384 ≤ 1456; decide)

theorem operand_reads {l : Layout} {pool : Region} {m : Memory} (allowed : Windows l pool m) (a : Operand) :
    ReadWindow (operandRegion l a) m := by
  cases a with
  | input i =>
    exact read_slice allowed.source (96 * i.val) 96 (by omega)
      (by change _ ≤ 288; have := i.isLt; omega)
  | temporary i =>
    exact read_slice allowed.workRead (96 * i.val) 96 (by omega)
      (by change _ ≤ 960; have := i.isLt; omega)

theorem result_writes {l : Layout} {pool : Region} {m : Memory} (allowed : Windows l pool m) (i : Fin 10) :
    WriteWindow (workSlot l i) m :=
  write_slice allowed.workWrite (96 * i.val) 96 (by omega) (by change _ ≤ 960; have := i.isLt; omega)

theorem Windows.transport {l : Layout} {pool : Region} {m n : Memory} (w : Windows l pool m)
    (same : ∀ a : Access, a.permitted m = true → a.permitted n = true) : Windows l pool n := by
  exact ⟨fun i h k => same _ (w.source i h k),
    fun i h k => same _ (w.workRead i h k),
    fun i h k => same _ (w.workWrite i h k),
    fun i h k => same _ (w.spillRead i h k),
    fun i h k => same _ (w.spillWrite i h k),
    fun i h k => same _ (w.table i h k)⟩

end Crypto.BlsG2Double.RISCV64
