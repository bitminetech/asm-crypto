import Proofs.AES128CTR.X86MixPlanes

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ARM64.Imported (region_store_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Poly1305.X86_64 (load_word_effect)

private theorem xtime_other_word (s : Cpu) (i : Fin 8) (addr : Val)
    (outside : ∀ k : Fin 8, 8 ≤ (addr + BitVec.ofNat 64 k.val - laneAddress (s.regs.get .rsp) i).toNat) :
    (xtimeLaneUpdate s i).readSize .q addr = s.mem.readSize .q addr := by
  unfold xtimeLaneUpdate
  dsimp only
  split
  · exact read_word_outside_store _ _ _ _ outside
  · split
    · rw [read_word_outside_store _ _ _ _ outside, read_word_outside_store _ _ _ _ outside]
    · exact read_word_outside_store _ _ _ _ outside

private theorem xtime_other_lane (s : Cpu) (i j : Fin 8) (ne : j ≠ i) :
    (xtimeLaneUpdate s i).readSize .q (laneAddress (s.regs.get .rsp) j) = readMixPlanes s .rsp j := by
  have geometry : ∀ (a b k : Fin 8), a ≠ b →
      8 ≤ (BitVec.ofNat 64 (8 * a.val + k.val) - BitVec.ofNat 64 (8 * b.val)).toNat := by decide +kernel
  apply xtime_other_word
  intro k
  rw [laneAddress, laneAddress, BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.bv_add_sub_add_left]
  exact geometry j i k ne

private theorem xtime_keeps_byte (s : Cpu) (i : Fin 8) (p : Val)
    (outside : 64 ≤ (p - s.regs.get .rsp).toNat) : (xtimeLaneUpdate s i).read p = s.mem.read p := by
  have apart : 8 ≤ (p - laneAddress (s.regs.get .rsp) i).toNat := by
    have inside := i.isLt
    exact region_store_delta _ _ _ _ _ (by omega) outside
  unfold xtimeLaneUpdate
  dsimp only
  split
  · exact store64_outside _ _ _ _ apart
  · split
    · rw [store64_outside _ _ _ _ apart, store64_outside _ _ _ _ apart]
    · exact store64_outside _ _ _ _ apart

private theorem xtime_lane_planes (s : Cpu) (i : Fin 8) (live : s.ms = none)
    (top : s.regs.get .r9 = readMixPlanes s .rdi 7)
    (separate : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp)) :
    let out := runXtimeLane s i
    readMixPlanes out .rdi = readMixPlanes s .rdi ∧
    (∀ j : Fin 8, readMixPlanes out .rsp j =
      if j = i then readMixPlanes s .rsp j ^^^ timesX (readMixPlanes s .rdi) j else readMixPlanes s .rsp j) := by
  obtain ⟨mem, _, regs, _⟩ := xtime_lane_effect s i live
  constructor
  · funext j
    unfold readMixPlanes
    rw [mem, regs .rdi (by decide)]
    exact xtime_other_word s i _ (separate.dataOutside j i)
  · intro j
    unfold readMixPlanes
    rw [mem, regs .rsp (by decide)]
    by_cases equal : j = i
    · subst j
      rw [if_pos rfl]
      exact xtime_lane_value s i top
    · rw [if_neg equal]
      exact xtime_other_lane s i j equal

structure XtimeProgress (s out : Cpu) (indices : List (Fin 8)) : Prop where
  data : readMixPlanes out .rdi = readMixPlanes s .rdi
  scratch : ∀ i : Fin 8, readMixPlanes out .rsp i =
    if i ∈ indices then readMixPlanes s .rsp i ^^^ timesX (readMixPlanes s .rdi) i else readMixPlanes s .rsp i
  regs : ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r
  live : out.ms = none
  pc : out.rip = s.rip + BitVec.ofNat 64 ((indices.flatMap xtimeLaneCode).map Instr.len).sum
  frame : ∀ p, 64 ≤ (p - s.regs.get .rsp).toNat → out.mem.read p = s.mem.read p

attribute [local irreducible] runXtimeLane

private theorem xtime_sequence (s : Cpu) (indices : List (Fin 8)) (distinct : indices.Nodup)
    (live : s.ms = none) (top : s.regs.get .r9 = readMixPlanes s .rdi 7)
    (separate : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp)) :
    XtimeProgress s (indices.foldl runXtimeLane s) indices := by
  induction indices generalizing s with
  | nil =>
    refine ⟨rfl, ?_, fun _ _ => rfl, live, ?_, fun _ _ => rfl⟩
    · simp
    · simp
  | cons i tail ih =>
    let next := runXtimeLane s i
    obtain ⟨memory, active, regs, pc⟩ := xtime_lane_effect s i live
    obtain ⟨data, scratch⟩ := xtime_lane_planes s i live top separate
    have apart : MixPlaneSeparation (next.regs.get .rdi) (next.regs.get .rsp) := by
      rw [regs .rdi (by decide), regs .rsp (by decide)]
      exact separate
    have first : next.regs.get .r9 = readMixPlanes next .rdi 7 := by
      rw [regs .r9 (by decide), data]
      exact top
    have remaining := List.nodup_cons.mp distinct
    have last := ih next remaining.2 active first apart
    refine ⟨last.data.trans data, ?_, fun r other => (last.regs r other).trans (regs r other), last.live, ?_, ?_⟩
    · intro j
      change readMixPlanes (tail.foldl runXtimeLane next) .rsp j = _
      rw [last.scratch j, data, scratch j]
      by_cases equal : j = i
      · subst j
        simp only [if_neg remaining.1, List.mem_cons_self, if_true]
      · simp only [List.mem_cons, equal, false_or, if_false]
    · change (tail.foldl runXtimeLane next).rip = _
      rw [last.pc, pc, List.flatMap_cons, List.map_append, List.sum_append, BitVec.ofNat_add, BitVec.add_assoc]
    · intro p outside
      have far : 64 ≤ (p - next.regs.get .rsp).toNat := by rwa [regs .rsp (by decide)]
      exact (last.frame p far).trans (by rw [memory]; exact xtime_keeps_byte s i p outside)

def finishMixColumns (s : Cpu) : Cpu :=
  (List.finRange 8).foldl runXtimeLane (step mixTopLoad s)

set_option maxRecDepth 8192 in
theorem finish_mix_columns_effect (s : Cpu) (live : s.ms = none)
    (separate : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp)) :
    let out := finishMixColumns s
    readMixPlanes out .rdi = readMixPlanes s .rdi ∧
    readMixPlanes out .rsp = xorPlanes (readMixPlanes s .rsp) (timesX (readMixPlanes s .rdi)) ∧
    (∀ r, r ≠ .rax → r ≠ .r9 → out.regs.get r = s.regs.get r) ∧
    out.ms = none ∧ out.rip = s.rip + 85#64 ∧
    (∀ p, 64 ≤ (p - s.regs.get .rsp).toNat → out.mem.read p = s.mem.read p) := by
  let ready := step mixTopLoad s
  have load : ready = _ := load_word_effect s .r9 .rdi 56#64 4 live
  have regs (r : GPR) (other : r ≠ .r9) : ready.regs.get r = s.regs.get r := by
    rw [load]
    change (s.regs.set .r9 _).get r = _
    exact Regs.get_set_ne _ _ _ _ other.symm
  have same (r : GPR) (other : r ≠ .r9) : readMixPlanes ready r = readMixPlanes s r := by
    unfold readMixPlanes
    rw [regs r other]
    have mem : ready.mem = s.mem := by rw [load]
    rw [mem]
  have first : ready.regs.get .r9 = readMixPlanes ready .rdi 7 := by
    rw [same .rdi (by decide), load]
    change (s.regs.set .r9 _).get .r9 = _
    rw [Regs.get_set_same]
    rfl
  have active : ready.ms = none := by rw [load]; exact live
  have apart : MixPlaneSeparation (ready.regs.get .rdi) (ready.regs.get .rsp) := by
    rw [regs .rdi (by decide), regs .rsp (by decide)]
    exact separate
  have result := xtime_sequence ready (List.finRange 8) (by decide +kernel) active first apart
  refine ⟨result.data.trans (same .rdi (by decide)), ?_,
    fun r scratch top => (result.regs r scratch).trans (regs r top), result.live, ?_, ?_⟩
  · funext i
    unfold finishMixColumns
    rw [result.scratch i, if_pos (List.mem_finRange i), same .rsp (by decide), same .rdi (by decide)]
    rfl
  · have bytes : (((List.finRange 8).flatMap xtimeLaneCode).map Instr.len).sum = 81 := by decide +kernel
    have cursor : ready.rip = s.rip + 4#64 := by rw [load]
    unfold finishMixColumns
    rw [result.pc, cursor, bytes, BitVec.add_assoc]
    rfl
  · intro p outside
    have far : 64 ≤ (p - ready.regs.get .rsp).toNat := by rwa [regs .rsp (by decide)]
    exact (result.frame p far).trans (by rw [load])

end Crypto.AES128CTR.X86_64
