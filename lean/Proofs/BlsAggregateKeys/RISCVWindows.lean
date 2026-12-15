import Proofs.BlsAggregateKeys.RISCVAddPair
import Proofs.BlsAggregateKeys.RISCVMoveTrace
import Proofs.BlsG1AddAffine.CopyValues

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restrictMem)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpFromBytes64.RISCV64 (double_read_window double_write_window add_aligned)
open Crypto.ARM64.Imported (canWrite_cells_eq canRead_cells_eq)
open Crypto.BlsG1AddAffine.RISCV64 (ReadWindow WriteWindow)

set_option maxRecDepth 19000
set_option maxHeartbeats 4800000

variable {s : Session} {t : Position}

theorem local_read (s : Session) (t : Position) (x : Addr) (held : (sc s.cpu).protected x) :
    (localCPU s t).mem.canRead x 1 = t.cpu.mem.canRead x 1 := by
  apply restricted_read
  intro i hi
  have : i = 0 := by omega
  simpa [this] using held

theorem local_write (s : Session) (t : Position) (x : Addr) (held : (sc s.cpu).exclusive x) :
    (localCPU s t).mem.canWrite x 1 = t.cpu.mem.canWrite x 1 := by
  apply canWrite_cells_eq
  intro i hi
  have : i = 0 := by omega
  apply local_owned
  simpa [this] using held

theorem Running.read (a : Running s t) {r : Region} (v : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (inside : ∀ p, r.Contains p → (layoutAt s.cpu).area.Contains p) : ReadWindow r (localCPU s t).mem :=
  double_read_window v aligned (fun x hit =>
    (local_read s t x (.inr (.inl (inside x hit)))).trans (a.readStack x (inside x hit)))

theorem Running.write (a : Running s t) {r : Region} (v : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (inside : ∀ p, r.Contains p → (layoutAt s.cpu).area.Contains p) : WriteWindow r (localCPU s t).mem :=
  double_write_window v aligned (fun x hit =>
    (local_write s t x (.inl (inside x hit))).trans (a.writeStack x (inside x hit)))

theorem Running.readShared (a : Running s t) {r : Region} (v : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (inside : ∀ p, r.Contains p → (sc s.cpu).shared p)
    (read : ∀ p, r.Contains p → s.cpu.mem.canRead p 1 = true) : ReadWindow r (localCPU s t).mem :=
  double_read_window v aligned (fun x hit =>
    (local_read s t x (.inl (inside x hit))).trans ((a.grants x (.inl (inside x hit))).2 (read x hit)))

theorem Session.low (s : Session) : (layoutAt s.cpu).low.toNat % 8 = 0 := by
  have := s.low_aligned
  omega

theorem Session.acc_inside (s : Session) (p : Addr) (hit : (pointRegion (layoutAt s.cpu).low).Contains p) :
    (layoutAt s.cpu).area.Contains p :=
  s.res.placed.good.inside _ _ s.res.placed.good.workspace_fits p (s.res.placed.good.acc_inside _ hit)

theorem Running.accRead (a : Running s t) :
    Read (localCPU s t) (layoutAt s.cpu).low 18 :=
  fun i hi => a.read s.res.placed.acc.1 s.low s.acc_inside (8 * i) (by simp) (by change 8 * i+8 ≤ 144;omega)

theorem Running.accWrite (a : Running s t) :
    Write (localCPU s t) (layoutAt s.cpu).low 18 :=
  fun i hi => a.write s.res.placed.acc.1 s.low s.acc_inside (8 * i) (by simp) (by change 8 * i+8 ≤ 144;omega)

theorem Session.res_valid (s : Session) : (pointRegion ((layoutAt s.cpu).low+240#64)).Valid := by
  have h := s.res.placed.good.extent (2768+240) 144 (by change 2768+240+144 ≤ 3264;decide)
  change ((layoutAt s.cpu).result 240).Valid at h
  rw [Stack.result_eq] at h;exact h

theorem Session.separate (s : Session) :
    (pointRegion (layoutAt s.cpu).low).Disjoint (pointRegion ((layoutAt s.cpu).low+240#64)) ∧
    ∀ p, (pointRegion ((layoutAt s.cpu).low+240#64)).Contains p → (layoutAt s.cpu).area.Contains p := by
  have g := s.res.placed.good
  have sep := g.result_separate 240 (by decide) (by change 240+144+112 ≤ 496;decide)
  rw [Stack.accumulator_eq,Stack.result_eq] at sep
  exact ⟨sep.1,fun p h => g.inside _ _ g.workspace_fits p (sep.2.2 p h)⟩

theorem Running.resRead (a : Running s t) :
    Read (localCPU s t) ((layoutAt s.cpu).low+240#64) 18 :=
  fun i hi => a.read s.res_valid (add_aligned (off := 240) s.low (by decide)) s.separate.2
    (8 * i) (by simp) (by change 8 * i+8 ≤ 144;omega)

end Crypto.BlsAggregateKeys.RISCV64
