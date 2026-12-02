import Proofs.AES128CTR.X86EncryptRound
import Proofs.AES128CTR.Cipher

namespace Crypto.AES128CTR.X86_64

open X86

def encryptScheduleAddress (s : Cpu) (i : Fin 11) : Val :=
  s.regs.get .rbx + BitVec.ofNat 64 (64 * i.val)

def encryptSchedule (s : Cpu) (i : Fin 11) : Planes 64 :=
  encryptReadPlanes s (encryptScheduleAddress s i)

def runEncryptRounds (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => executeEncryptRound (runEncryptRounds s n)

def encryptRoundPrefix (keys : Fin 11 → Planes 64) (input : Planes 64) : Nat → Planes 64
  | 0 => input
  | n + 1 => mixRound (substitute (encryptRoundPrefix keys input n)) (keys (Fin.ofNat 11 (n + 1))) (n != 9)

theorem round_prefix_encrypt (keys : Fin 11 → Planes 64) (input : Planes 64) :
    encryptRoundPrefix keys (xorPlanes input (keys 0)) 10 = encryptPlanes keys input := rfl

def EncryptScheduleOutside (s : Cpu) : Prop :=
  ∀ (r : Fin 11) (i j : Fin 8),
    OutsideEncryptRound s (laneAddress (encryptScheduleAddress s r) i + BitVec.ofNat 64 j.val)

theorem encrypt_key_index (n : Fin 10) : BitVec.ofNat 64 (n.val + 1) <<< 6 =
    BitVec.ofNat 64 (64 * ((Fin.ofNat 11 (n.val + 1)).val)) := by fin_cases n <;> decide +kernel

attribute [local irreducible] executeEncryptRound

set_option maxRecDepth 8192 in
theorem encrypt_round_prefix_effect (base : Val) (s : Cpu) (first : s.regs.get .r12 = 1#64)
    (pc : s.rip = encryptPC base 0x36) (live : s.ms = none)
    (targets : EncryptRoundTargets base) (apart : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10)
    (access : ∀ r : Fin 10, r.val < count → EncryptRoundAccess base (runEncryptRounds s r.val)) :
    let out := runEncryptRounds s count
    encryptReadPlanes out (s.regs.get .rbp) =
      encryptRoundPrefix (encryptSchedule s) (encryptReadPlanes s (s.regs.get .rbp)) count ∧
    (∀ r, EncryptSavedRegister r → out.regs.get r = s.regs.get r) ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .r12 = BitVec.ofNat 64 (count + 1) ∧ out.ms = none ∧
    out.rip = encryptPC base (if count < 10 then 0x36 else 0x62) ∧
    (∀ p, OutsideEncryptRound s p → out.mem.read p = s.mem.read p) := by
  induction count with
  | zero => exact ⟨rfl, fun _ _ => rfl, rfl, first, live, pc, fun _ _ => rfl⟩
  | succ n ih =>
    let round : Fin 10 := ⟨n, by omega⟩
    let prior := runEncryptRounds s n
    obtain ⟨priorValue, keep, sp, index, active, cursor, frame⟩ := ih (by omega) (fun r fit => access r (by omega))
    have onLoop : prior.rip = encryptPC base 0x36 := by rw [cursor, if_pos (show n < 10 by omega)]
    obtain ⟨value, keepAfter, next, stackAfter, statusAfter, pcAfter, outsideAfter⟩ :=
      encrypt_round_effect base prior round active onLoop index targets (access round (Nat.lt_succ_self n))
    have data := keep .rbp (Or.inr (Or.inl rfl))
    have schedule := keep .rbx (Or.inl rfl)
    refine ⟨?_, fun r kept => (keepAfter r kept).trans (keep r kept), stackAfter.trans sp, next, statusAfter, pcAfter, ?_⟩
    · have address : encryptMixKey prior = encryptScheduleAddress s (Fin.ofNat 11 (n + 1)) := by
        unfold encryptMixKey encryptScheduleAddress
        rw [schedule, index, show BitVec.ofNat 64 (n + 1) <<< 6 =
          BitVec.ofNat 64 (64 * (Fin.ofNat 11 (n + 1)).val) from encrypt_key_index round]
      have key : encryptReadPlanes prior (encryptMixKey prior) = encryptSchedule s (Fin.ofNat 11 (n + 1)) := by
        rw [address]
        funext i
        apply Mem.readN_congr _ _ _ 8
        intro j fits
        exact frame _ (apart (Fin.ofNat 11 (n + 1)) i ⟨j, fits⟩)
      change encryptReadPlanes (executeEncryptRound prior) (s.regs.get .rbp) = _
      rw [← data, value, key, data, priorValue]
      rfl
    · intro p allowed
      have previous : OutsideEncryptRound prior p := by
        constructor
        · rw [data]
          exact allowed.data
        · rw [sp]
          exact allowed.stack
      exact (outsideAfter p previous).trans (frame p allowed)

theorem encrypt_rounds_effect (base : Val) (s : Cpu) (first : s.regs.get .r12 = 1#64)
    (pc : s.rip = encryptPC base 0x36) (live : s.ms = none)
    (targets : EncryptRoundTargets base) (access : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds s r.val))
    (apart : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10) :
    let out := runEncryptRounds s count
    encryptReadPlanes out (s.regs.get .rbp) =
      encryptRoundPrefix (encryptSchedule s) (encryptReadPlanes s (s.regs.get .rbp)) count ∧
    (∀ r, EncryptSavedRegister r → out.regs.get r = s.regs.get r) ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .r12 = BitVec.ofNat 64 (count + 1) ∧ out.ms = none ∧
    out.rip = encryptPC base (if count < 10 then 0x36 else 0x62) ∧
    (∀ p, OutsideEncryptRound s p → out.mem.read p = s.mem.read p) :=
  encrypt_round_prefix_effect base s first pc live targets apart count bound (fun r _ => access r)

end Crypto.AES128CTR.X86_64
