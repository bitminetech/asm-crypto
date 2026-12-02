import Proofs.AES128CTR.RISCV64ScheduleRound
import Proofs.AES128CTR.SchedulePlanes

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (region_store_delta bv_add_sub_add_left)

def expandedSlotAddress (s : CPU) (i : Fin 11) : BitVec 64 := s.reg 18#5 + BitVec.ofNat 64 (64 * i.val)
def scheduleSourceAddress (s : CPU) (i : Fin 11) (lane : Fin 8) : BitVec 64 :=
  s.reg 2#5 + BitVec.ofNat 64 (16 * i.val + 8 * (lane.val % 2))

def scheduleSourceWords (s : CPU) (i : Fin 11) : Words := fun lane =>
  s.mem.read64 (scheduleSourceAddress s i lane)

def runScheduleRounds (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => executeScheduleRound (runScheduleRounds s n)

structure OutsideSchedule (s : CPU) (p : BitVec 64) : Prop where
  slots : 704 ≤ (p - s.reg 18#5).toNat
  scratch : 16 ≤ (p - (s.reg 2#5 - 16#64)).toNat

structure ScheduleDisjoint (s : CPU) : Prop where
  source : ∀ (r : Fin 11) (i j : Fin 8),
    OutsideSchedule s (scheduleSourceAddress s r i + BitVec.ofNat 64 j.val)
  slot : ∀ (r : Fin 11) (i j : Fin 8),
    16 ≤ (mixLaneAddress (expandedSlotAddress s r) i + BitVec.ofNat 64 j.val - (s.reg 2#5 - 16#64)).toNat

structure ScheduleProgress (base : BitVec 64) (s out : CPU) (n : Nat) : Prop where
  values : ∀ r : Fin 11, readPlanesAt out (expandedSlotAddress s r) =
    if r.val < n then bitslice (scheduleSourceWords s r) else readPlanesAt s (expandedSlotAddress s r)
  baseKey : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5
  index : out.reg 19#5 = BitVec.ofNat 64 n
  pc : out.pc = expandPC base (if n < 11 then 0xae else 0xf0)
  outside : ∀ p, OutsideSchedule s p → out.mem.cells p = s.mem.cells p

private theorem schedule_number (s : CPU) (r : Fin 11) (count : s.reg 19#5 = BitVec.ofNat 64 r.val) :
    scheduleSlot s = expandedSlotAddress s r ∧ (fun i : Fin 8 => scheduleLanes s i.val) = scheduleSourceWords s r := by
  obtain ⟨slot, source⟩ := schedule_slot_index s r count
  refine ⟨slot, ?_⟩
  funext i
  unfold scheduleLanes scheduleSourceWords scheduleSourceAddress
  rw [source, BitVec.ofNat_add, BitVec.add_assoc]

private theorem separate_schedule_slots (s : CPU) (r t : Fin 11) (i j : Fin 8) (diff : r ≠ t) :
    64 ≤ (mixLaneAddress (expandedSlotAddress s r) i + BitVec.ofNat 64 j.val - expandedSlotAddress s t).toNat := by
  unfold expandedSlotAddress mixLaneAddress
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub]
  have fit := r.isLt
  have fit' := t.isLt
  have byte := i.isLt
  have byte' := j.isLt
  have notSame : r.val ≠ t.val := fun h => diff (Fin.ext h)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * r.val + (8 * i.val + j.val) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 64 * t.val < 2 ^ 64)]
  by_cases after : t.val < r.val
  · have normal : 2 ^ 64 - 64 * t.val + (64 * r.val + (8 * i.val + j.val)) =
        2 ^ 64 + (64 * r.val + (8 * i.val + j.val) - 64 * t.val) := by omega
    rw [normal, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

attribute [local irreducible] executeScheduleRound

set_option maxRecDepth 8192 in
theorem schedule_prefix_effect (base : BitVec 64) (s : CPU) (n : Nat) (limit : n ≤ 11)
    (pc : s.pc = expandPC base 0xae) (aligned : base.toNat % 2 = 0) (count : s.reg 19#5 = 0#64)
    (apart : ScheduleDisjoint s)
    (access : ∀ i : Fin 11, i.val < n → BitsliceLeafSeparation (enterScheduleSlot (runScheduleRounds s i.val))) : ScheduleProgress base s (runScheduleRounds s n) n := by
  induction n with
  | zero => exact ⟨fun _ => rfl, rfl, rfl, count, pc, fun _ _ => rfl⟩
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let prior := runScheduleRounds s n
    let out := executeScheduleRound prior
    have prev := ih (by omega) (fun i h => access i (by omega))
    have atLoop : prior.pc = expandPC base 0xae := by rw [show prior.pc = _ from prev.pc, if_pos (show n < 11 by omega)]
    have effect := schedule_round_effect base prior i aligned atLoop prev.index (access i (Nat.lt_succ_self n))
    obtain ⟨address, sourceWords⟩ := schedule_number prior i prev.index
    have destination : scheduleSlot prior = expandedSlotAddress s i := by
      rw [address, expandedSlotAddress, expandedSlotAddress, prev.baseKey]
    have sameSource : scheduleSourceWords prior i = scheduleSourceWords s i := by
      funext lane
      unfold scheduleSourceWords scheduleSourceAddress
      rw [prev.stack]
      apply read64_eq_of_cells
      intro j
      exact prev.outside _ (apart.source i lane j)
    refine ⟨?_, effect.schedule.trans prev.baseKey, effect.stack.trans prev.stack, effect.index, effect.pc, ?_⟩
    · intro r
      change readPlanesAt out (expandedSlotAddress s r) = _
      by_cases same : r = i
      · subst r
        rw [← destination, show readPlanesAt out (scheduleSlot prior) = _ from effect.data, sourceWords, sameSource,
          if_pos (show i.val < n + 1 from Nat.lt_succ_self n)]
      · have neq : r.val ≠ n := fun h => same (Fin.ext h)
        have untouched : readPlanesAt out (expandedSlotAddress s r) = readPlanesAt prior (expandedSlotAddress s r) := by
          funext lane
          unfold readPlanesAt
          apply read64_eq_of_cells
          intro j
          exact effect.frame _ (by rw [destination]; exact separate_schedule_slots s r i lane j same)
            (by rw [leafStack, prev.stack]; exact apart.slot r lane j)
        rw [untouched, show readPlanesAt prior (expandedSlotAddress s r) = _ from prev.values r]
        by_cases earlier : r.val < n
        · rw [if_pos earlier, if_pos (show r.val < n + 1 by omega)]
        · rw [if_neg earlier, if_neg (show ¬r.val < n + 1 by omega)]
    · intro p safe
      have data : 64 ≤ (p - scheduleSlot prior).toNat := by
        rw [destination]
        exact region_store_delta _ _ _ _ _ (by have := i.isLt; omega) safe.slots
      exact (effect.frame p data (by rw [leafStack, prev.stack]; exact safe.scratch)).trans (prev.outside p safe)

theorem schedule_loop_effect (base : BitVec 64) (s : CPU) (n : Nat) (limit : n ≤ 11)
    (pc : s.pc = expandPC base 0xae) (aligned : base.toNat % 2 = 0) (count : s.reg 19#5 = 0#64)
    (access : ∀ i : Fin 11, BitsliceLeafSeparation (enterScheduleSlot (runScheduleRounds s i.val)))
    (apart : ScheduleDisjoint s) : ScheduleProgress base s (runScheduleRounds s n) n :=
  schedule_prefix_effect base s n limit pc aligned count apart (fun i _ => access i)

end Crypto.AES128CTR.RISCV64
