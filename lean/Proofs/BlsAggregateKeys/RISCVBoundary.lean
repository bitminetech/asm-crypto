import Proofs.BlsAggregateKeys.RISCVRestoreTrace
import Proofs.BlsAggregateKeys.RISCVCaptureTrace
import Proofs.BlsAggregateKeys.RISCVEmpty

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_mem)
open Crypto.BlsFpFromBytes64.RISCV64 (double_read_window)
open Crypto.ARM64.Imported (canRead_cells_eq)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

def slots (c : CPU) : Region := ⟨c.reg 2#5 - 112#64,112⟩

theorem Session.saved_eq (s : Session) : (layoutAt s.cpu).savedArea = slots s.cpu :=
  s.res.placed.good.saved_eq

theorem Session.saved_valid (s : Session) : (slots s.cpu).Valid := by
  rw [← s.saved_eq]
  exact s.res.placed.good.extent _ _ (by change 3264-112+112 ≤ 3264;decide)

theorem Session.saved_inside (s : Session) (p : Addr) (hit : (slots s.cpu).Contains p) :
    (layoutAt s.cpu).area.Contains p := by
  rw [← s.saved_eq] at hit
  exact s.res.placed.good.inside _ _ (by change 3264-112+112 ≤ 3264;decide) p hit

theorem Session.saved_outside (s : Session) (p : Addr) (hit : (slots s.cpu).Contains p) :
    Outside s.cpu p := by
  have g := s.res.placed.good
  refine ⟨.inl (s.saved_inside p hit),?_,?_⟩ <;> rw [← s.saved_eq] at hit
  · exact fun h => g.separate 0 2768 (3264-112) 112 (by decide)
      (by change 3264-112+112 ≤ 3264;decide) p ⟨h,hit⟩
  · exact fun h => g.workspace_saved p ⟨h,hit⟩

theorem Session.saved_align (s : Session) : (slots s.cpu).base.toNat % 8 = 0 := by
  change (s.cpu.reg 2#5 - 112#64).toNat % 8 = 0
  have := s.res.room
  have := s.res.stackAlign
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by omega)]
  omega

theorem Session.local_header (s : Session) : header (localCPU s s.first) = header s.cpu := by
  unfold header Header.read
  change Header.mk (listBase s.cpu) _ _ _ = _
  simp only [localCPU,view_mem,restricted_read64]
  rfl

theorem Session.local_placed (s : Session) : Placed (localCPU s s.first) := by
  unfold Placed
  rw [s.local_header]
  exact s.res.placed

theorem Session.header_reads (s : Session) (i : Nat) (hi : i + 8 ≤ 24) (align : i % 8 = 0) :
    (Access.read (listBase s.cpu + BitVec.ofNat 64 i) .double).permitted
      (saved (localCPU s s.first)).mem = true := by
  have v := s.res.placed
  apply double_read_window v.input.valid v.input.baseAligned _ i align
  · change _ ≤ (header s.cpu).size
    have := v.input.fits
    have := v.input.afterHeader
    omega
  intro p hit
  have held : (sc s.cpu).shared p := .inr (.inr (.inr (.inr hit)))
  refine Eq.trans ?_ ((local_read s s.first p (.inl held)).trans (s.res.readInput p hit))
  apply canRead_cells_eq
  intro j hj
  have : j = 0 := by omega
  simp [this]
  exact (saved_frame _ s.local_placed.good).outside s.local_placed.good p (fun h => v.keysStack p ⟨hit,h⟩)

structure CapturedAt (s : Session) (t : Position) : Prop where
  active : Active s t
  source : t.cpu.reg 9#5 = listBase s.cpu
  dest : t.cpu.reg 18#5 = (output s.cpu).base
  offset : t.cpu.reg 19#5 = BitVec.ofNat 64 (header s.cpu).offset
  count : t.cpu.reg 20#5 = (header s.cpu).remaining 0
  pc : t.cpu.pc = s.cpu.pc + if (header s.cpu).count = 0 then 238#64 else 44#64

theorem Session.enter (s : Session) : ∃ t, Route s s.first
    (observations capture (localCPU s s.first)) t ∧ CapturedAt s t := by
  have run := capture_path s.cpu (localCPU s s.first) rfl s.begin.loaded s.begin.exec
    (fun j => s.begin.write s.saved_valid s.saved_align s.saved_inside (8*j.val) (by simp)
      (by change 8*j.val+8 ≤ 112;omega))
    (s.header_reads 8 (by decide) (by decide)) (s.header_reads 16 (by decide) (by decide))
  obtain ⟨t,r,v⟩ := s.begin.retire run
  have h := capture_effect _ (intact _ s.local_placed)
  refine ⟨t,r,⟨s.begin.next r,(v.reg _).symm.trans h.stack,?_⟩,
    (v.reg _).symm.trans h.source,(v.reg _).symm.trans h.output,
    (v.reg _).symm.trans (h.offset.trans ?_), (v.reg _).symm.trans (h.count.trans ?_),
    v.pc.symm.trans (h.pc.trans ?_)⟩
  · intro p live
    rw [← v.owned p live.1,h.memory]
  all_goals rw [s.local_header] <;> rfl

end Crypto.BlsAggregateKeys.RISCV64
