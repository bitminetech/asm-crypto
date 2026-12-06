import Proofs.BlsG2Add.RISCVResources
import Proofs.BlsG2Double.RISCVStageWindows

set_option autoImplicit false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.RISCV64 (Addr CPU Memory Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice)

structure Windows (l : Layout) (pool : Region) (m : Memory) : Prop where
  source : ∀ side, ReadWindow (pointRegion (source l side)) m
  workRead : ReadWindow (workRegion l) m
  workWrite : WriteWindow (workRegion l) m
  spillRead : ReadWindow l.spill m
  spillWrite : WriteWindow l.spill m
  table : ReadWindow pool m

theorem entry_windows {base : Addr} (c : Invocation base) : Windows (layout c.cpu) (poolRegion c.cpu) c.cpu.mem := by
  refine ⟨c.readSource, ?_, ?_, ?_, ?_, c.readPool⟩
  · rw [work_slice]
    exact read_slice c.readStack 1456 1056 (by decide) (by change 2512 ≤ 2624; decide)
  · rw [work_slice]
    exact write_slice c.writeStack 1456 1056 (by decide) (by change 2512 ≤ 2624; decide)
  · rw [spill_slice]
    exact read_slice c.readStack 1072 384 (by decide) (by change 1456 ≤ 2624; decide)
  · rw [spill_slice]
    exact write_slice c.writeStack 1072 384 (by decide) (by change 1456 ≤ 2624; decide)

theorem operand_reads {l : Layout} {pool : Region} {m : Memory} (allowed : Windows l pool m) (a : Operand) :
    ReadWindow (operandRegion l a) m := by
  cases a with
  | first i =>
    exact read_slice (allowed.source false) (96 * i.val) 96 (by omega)
      (by change _ ≤ 288; have := i.isLt; omega)
  | second i =>
    exact read_slice (allowed.source true) (96 * i.val) 96 (by omega)
      (by change _ ≤ 288; have := i.isLt; omega)
  | temporary i =>
    exact read_slice allowed.workRead (96 * i.val) 96 (by omega)
      (by change _ ≤ 1056; have := i.isLt; omega)

theorem result_writes {l : Layout} {pool : Region} {m : Memory} (allowed : Windows l pool m) (i : Fin 11) :
    WriteWindow (workSlot l i) m :=
  write_slice allowed.workWrite (96 * i.val) 96 (by omega) (by change _ ≤ 1056; have := i.isLt; omega)

theorem Windows.transport {l : Layout} {pool : Region} {m n : Memory} (w : Windows l pool m)
    (same : ∀ a : Access, a.permitted m = true → a.permitted n = true) : Windows l pool n := by
  exact ⟨fun side i h k => same _ (w.source side i h k),
    fun i h k => same _ (w.workRead i h k),
    fun i h k => same _ (w.workWrite i h k),
    fun i h k => same _ (w.spillRead i h k),
    fun i h k => same _ (w.spillWrite i h k),
    fun i h k => same _ (w.table i h k)⟩

end Crypto.BlsG2Add.RISCV64
