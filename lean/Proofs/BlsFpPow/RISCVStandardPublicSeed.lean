import Proofs.BlsFpPow.RISCVStandardPublicTable
import Proofs.BlsFpPow.RISCVStandardTableSeed

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

private theorem spill_public (lanes : List FrameSlot) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (lanes.map save) s = observations (lanes.map save) t ∧
      (execute (lanes.map save) s).pc = (execute (lanes.map save) t).pc := by
  induction lanes generalizing s t with
  | nil => exact ⟨rfl, pc⟩
  | cons lane rest ih =>
    let s' := (save lane).step s
    let t' := (save lane).step t
    have pc' : s'.pc = t'.pc := by change s.pc + 4#64 = t.pc + 4#64; rw [pc]
    have sp' : s'.reg 2#5 = t'.reg 2#5 := sp
    have ⟨seen, linear⟩ := ih pc' sp'
    refine ⟨?_, linear⟩
    have store : (save lane).accesses s = (save lane).accesses t := by
      change [Access.fetch s.pc 4, Access.write (s.reg 2#5 + BitVec.ofNat 64 (816 + 8 * lane.index)) .double] =
        [Access.fetch t.pc 4, Access.write (t.reg 2#5 + BitVec.ofNat 64 (816 + 8 * lane.index)) .double]
      rw [pc, sp]
    change (save lane).accesses s :: observations (rest.map save) s' =
      (save lane).accesses t :: observations (rest.map save) t'
    rw [store, seen]

private theorem capture_observations (s : CPU) :
    observations capture s = [Access.fetch s.pc 4] ::
      (observations (frameSlots.map save) (reserve.step s) ++
        observations entryMoves (execute (frameSlots.map save) (reserve.step s))) := by
  have shape : capture = reserve :: (frameSlots.map save ++ entryMoves) := rfl
  have first : reserve.accesses s = [Access.fetch s.pc 4] := rfl
  change observations capture s = [Access.fetch s.pc 4] ::
    (observations (frameSlots.map save) (reserve.step s) ++
      observations entryMoves (execute (frameSlots.map save) (reserve.step s)))
  rw [shape, observations, first, observations_append]

private theorem entry_moves_linear : ∀ op ∈ entryMoves, FetchLinear op := by
  intro op h
  simp only [entryMoves, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

private theorem reserve_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    (reserve.step s).pc = (reserve.step t).pc ∧ (reserve.step s).reg 2#5 = (reserve.step t).reg 2#5 := by
  constructor
  · change s.pc + 4#64 = t.pc + 4#64
    rw [pc]
  · change ((s.advance 4).put 2#5 (s.reg 2#5 + (-928#64))).reg 2#5 = _
    change _ = ((t.advance 4).put 2#5 (t.reg 2#5 + (-928#64))).reg 2#5
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, sp]

set_option maxRecDepth 16000 in
private theorem abstract_capture_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations capture s = observations capture t := by
  obtain ⟨firstPC, firstSP⟩ := reserve_public pc sp
  obtain ⟨saves, after⟩ := spill_public frameSlots firstPC firstSP
  have seen := (fetch_linear_public entryMoves after entry_moves_linear).1
  rw [capture_observations s, capture_observations t, pc, saves, seen]

theorem capture_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    observations capture a.cpu = observations capture b.cpu :=
  abstract_capture_public (a.pc.trans b.pc.symm) same.stack

set_option maxRecDepth 16000 in
theorem seed_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (first : SeedAddresses base a.cpu) (second : SeedAddresses base b.cpu) :
    seedEvents a.cpu = seedEvents b.cpu := by
  have entryS := capture_effect a.cpu
  have entryT := capture_effect b.cpu
  have entry : (execute capture a.cpu).pc = (execute capture b.cpu).pc := by
    rw [entryS.pc, entryT.pc, a.pc, b.pc]
  have onePrep := (fetch_linear_public OneSite.table.prepare entry OneSite.table.prepare_fetch).1
  have oneCopy := repeated_copy_public 6 (first.onePC.trans second.onePC.symm) (first.oneSource.trans second.oneSource.symm)
    (first.oneDestination.trans ((same.slot 1).trans second.oneDestination.symm))
  have inputPrep := (fetch_linear_public inputPointers (first.inputEntry.trans second.inputEntry.symm) input_prepare_fetch).1
  have copied := repeated_copy_public 6 (first.inputPC.trans second.inputPC.symm)
    (first.inputSource.trans (same.input.trans second.inputSource.symm))
    (first.inputDestination.trans ((same.slot 2).trans second.inputDestination.symm))
  simp only [seedEvents]
  rw [capture_public same, onePrep, oneCopy, inputPrep, copied]


set_option maxRecDepth 16000 in
theorem table_begin_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    ∃ s t events, events.length = 98 ∧ Native base a.cpu events s ∧ Native base b.cpu events t ∧
      TableAt a s 2 ∧ TableAt b t 2 := by
  obtain ⟨seedS, atS, addrsS⟩ := table_seeds_exact a
  obtain ⟨seedT, atT, addrsT⟩ := table_seeds_exact b
  have sharedSeed : Serial base b.cpu (seedEvents a.cpu) (seededOutput b.cpu) :=
    (seed_public same addrsS addrsT).symm ▸ seedT
  have imgS := a.images.wrapper_run seedS
  have imgT := b.images.wrapper_run seedT
  have initS := table_init_path a atS.pc imgS.wrapper imgS.wrapPlacement
  have initT := table_init_path b atT.pc imgT.wrapper imgT.wrapPlacement
  have initTrace := (fetch_linear_public tableInit (atS.pc.trans atT.pc.symm) table_init_linear).1
  have sharedInit : Serial base (seededOutput b.cpu) (observations tableInit (seededOutput a.cpu))
      (execute tableInit (seededOutput b.cpu)) := initTrace.symm ▸ initT
  refine ⟨_, _, _, ?_, Native.ofWrapper (seedS.append initS), Native.ofWrapper (sharedSeed.append sharedInit),
    table_initialized a atS, table_initialized b atT⟩
  rw [List.length_append, seed_count, observations_count]
  rfl

end Crypto.BlsFpPow.RISCV64.Standard
