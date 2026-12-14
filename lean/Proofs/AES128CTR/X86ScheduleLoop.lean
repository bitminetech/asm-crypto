import Proofs.AES128CTR.X86ScheduleRound
import Proofs.AES128CTR.SchedulePlanes

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ARM64.Imported (region_store_delta bv_add_sub_add_left)

def scheduleAddress (s : Cpu) (i : Fin 11) : Val := s.regs.get .rbp + BitVec.ofNat 64 (64 * i.val)
def scheduleSourceAddress (s : Cpu) (i : Fin 11) (lane : Fin 8) : Val :=
  s.regs.get .rsp + BitVec.ofNat 64 (16 * i.val + 8 * (lane.val % 2))

def scheduleSource (s : Cpu) (i : Fin 11) : Words := fun lane =>
  s.mem.readSize .q (scheduleSourceAddress s i lane)

def runScheduleRounds (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => executeScheduleRound (runScheduleRounds s n)

structure OutsideSchedule (s : Cpu) (p : Val) : Prop where
  slots : 704 ≤ (p - s.regs.get .rbp).toNat
  scratch : 40 ≤ (p - (s.regs.get .rsp - 40#64)).toNat

structure ScheduleDisjoint (s : Cpu) : Prop where
  source : ∀ (r : Fin 11) (i j : Fin 8),
    OutsideSchedule s (scheduleSourceAddress s r i + BitVec.ofNat 64 j.val)
  slot : ∀ (r : Fin 11) (i j : Fin 8),
    40 ≤ (laneAddress (scheduleAddress s r) i + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 40#64)).toNat

structure ScheduleProgress (base : Val) (s out : Cpu) (n : Nat) : Prop where
  values : ∀ r : Fin 11, encryptReadPlanes out (scheduleAddress s r) =
    if r.val < n then bitslice (scheduleSource s r) else encryptReadPlanes s (scheduleAddress s r)
  baseKey : out.regs.get .rbp = s.regs.get .rbp
  stack : out.regs.get .rsp = s.regs.get .rsp
  index : out.regs.get .r12 = BitVec.ofNat 64 n
  live : out.ms = none
  pc : out.rip = expandPC base (if n < 11 then 0x113 else 0x161)
  status : n ≠ 0 → out.regs.get .rax = 0#64
  outside : ∀ p, OutsideSchedule s p → out.mem.read p = s.mem.read p

theorem schedule_shift (r : Fin 11) :
    BitVec.ofNat 64 r.val <<< 6 = BitVec.ofNat 64 (64 * r.val) ∧
    BitVec.ofNat 64 r.val <<< 4 = BitVec.ofNat 64 (16 * r.val) := by fin_cases r <;> decide +kernel

private theorem schedule_number (s : Cpu) (r : Fin 11) (count : s.regs.get .r12 = BitVec.ofNat 64 r.val) :
    scheduleSlot s = scheduleAddress s r ∧ scheduleRawLanes s = scheduleSource s r := by
  refine ⟨?_, ?_⟩
  · rw [scheduleSlot, count, (schedule_shift r).1, scheduleAddress]
  · funext i
    unfold scheduleRawLanes scheduleRawBase scheduleSource scheduleSourceAddress
    rw [count, (schedule_shift r).2, BitVec.ofNat_add, BitVec.add_assoc, show
      (if i.val % 2 = 0 then 0#64 else 8#64) = BitVec.ofNat 64 (8 * (i.val % 2)) by fin_cases i <;> decide +kernel]

private theorem separate_schedule_slots (s : Cpu) (r t : Fin 11) (i j : Fin 8) (diff : r ≠ t) :
    64 ≤ (laneAddress (scheduleAddress s r) i + BitVec.ofNat 64 j.val - scheduleAddress s t).toNat := by
  unfold scheduleAddress laneAddress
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
theorem schedule_prefix_effect (base : Val) (s : Cpu) (n : Nat) (limit : n ≤ 11)
    (pc : s.rip = expandPC base 0x113) (live : s.ms = none) (count : s.regs.get .r12 = 0#64)
    (apart : ScheduleDisjoint s)
    (access : ∀ i : Fin 11, i.val < n → ScheduleRoundAccess base (runScheduleRounds s i.val)) : ScheduleProgress base s (runScheduleRounds s n) n := by
  induction n with
  | zero => exact ⟨fun _ => rfl, rfl, rfl, count, live, pc, fun no => (no rfl).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let prior := runScheduleRounds s n
    let out := executeScheduleRound prior
    have prev := ih (by omega) (fun i h => access i (by omega))
    have atLoop : prior.rip = expandPC base 0x113 := by rw [show prior.rip = _ from prev.pc, if_pos (show n < 11 by omega)]
    have effect := schedule_round_effect base prior i prev.live atLoop prev.index (access i (Nat.lt_succ_self n))
    obtain ⟨address, wards⟩ := schedule_number prior i prev.index
    have destination : scheduleSlot prior = scheduleAddress s i := by
      rw [address, scheduleAddress, scheduleAddress, prev.baseKey]
    have sameSource : scheduleSource prior i = scheduleSource s i := by
      funext lane
      unfold scheduleSource scheduleSourceAddress
      rw [prev.stack]
      apply Mem.readN_congr _ _ _ 8
      intro j bound
      exact prev.outside _ (apart.source i lane ⟨j, bound⟩)
    refine ⟨?_, effect.schedule.trans prev.baseKey, effect.stack.trans prev.stack, effect.index, effect.live, effect.cursor, fun _ => effect.status, ?_⟩
    · intro r
      change encryptReadPlanes out (scheduleAddress s r) = _
      by_cases same : r = i
      · subst r
        rw [← destination, show encryptReadPlanes out (scheduleSlot prior) = _ from effect.data, wards, sameSource,
          if_pos (show i.val < n + 1 from Nat.lt_succ_self n)]
      · have neq : r.val ≠ n := fun h => same (Fin.ext h)
        have untouched : encryptReadPlanes out (scheduleAddress s r) = encryptReadPlanes prior (scheduleAddress s r) := by
          funext lane
          unfold encryptReadPlanes
          apply Mem.readN_congr _ _ _ 8
          intro j width
          exact effect.frame _ ⟨by rw [destination]; exact separate_schedule_slots s r i lane ⟨j, width⟩ same,
            by rw [prev.stack]; exact apart.slot r lane ⟨j, width⟩⟩
        rw [untouched, show encryptReadPlanes prior (scheduleAddress s r) = _ from prev.values r]
        by_cases earlier : r.val < n
        · rw [if_pos earlier, if_pos (show r.val < n + 1 by omega)]
        · rw [if_neg earlier, if_neg (show ¬r.val < n + 1 by omega)]
    · intro p safe
      have data : 64 ≤ (p - scheduleSlot prior).toNat := by
        rw [destination]
        exact region_store_delta _ _ _ _ _ (by have := i.isLt; omega) safe.slots
      exact (effect.frame p ⟨data, by rw [prev.stack]; exact safe.scratch⟩).trans (prev.outside p safe)

theorem schedule_loop_effect (base : Val) (s : Cpu) (n : Nat) (limit : n ≤ 11)
    (pc : s.rip = expandPC base 0x113) (live : s.ms = none) (count : s.regs.get .r12 = 0#64)
    (access : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds s i.val))
    (apart : ScheduleDisjoint s) : ScheduleProgress base s (runScheduleRounds s n) n :=
  schedule_prefix_effect base s n limit pc live count apart (fun i _ => access i)

end Crypto.AES128CTR.X86_64
