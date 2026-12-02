import Proofs.AES128CTR.RISCV64EncryptRound
import Proofs.AES128CTR.Cipher

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def scheduleAddress (s : CPU) (i : Fin 11) : BitVec 64 :=
  encryptScheduleRegister s + BitVec.ofNat 64 (64 * i.val)

def readSchedule (s : CPU) (i : Fin 11) : Planes 64 :=
  readPlanesAt s (scheduleAddress s i)

def runEncryptRounds (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => executeEncryptRound (runEncryptRounds s n)

def encryptRoundPrefix (keys : Fin 11 → Planes 64) (input : Planes 64) : Nat → Planes 64
  | 0 => input
  | n + 1 => mixRound (substitute (encryptRoundPrefix keys input n)) (keys (Fin.ofNat 11 (n + 1))) (n != 9)

theorem round_prefix_encrypt (keys : Fin 11 → Planes 64) (input : Planes 64) :
    encryptRoundPrefix keys (xorPlanes input (keys 0)) 10 = encryptPlanes keys input := rfl

def EncryptScheduleOutside (s : CPU) : Prop :=
  ∀ (r : Fin 11) (i j : Fin 8), OutsideRound s (mixLaneAddress (scheduleAddress s r) i + BitVec.ofNat 64 j.val)

attribute [local irreducible] executeEncryptRound

set_option maxRecDepth 8192 in
theorem encrypt_round_prefix_effect (base : BitVec 64) (s : CPU) (first : encryptRoundRegister s = 1#64)
    (pc : s.pc = encryptPC base 0x4e) (aligned : base.toNat % 2 = 0)
    (apart : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10)
    (access : ∀ r : Fin 10, r.val < count → EncryptRoundAccess (runEncryptRounds s r.val) r) :
    let out := runEncryptRounds s count
    readPlanesAt out (encryptDataRegister s) =
      encryptRoundPrefix (readSchedule s) (readPlanesAt s (encryptDataRegister s)) count ∧
    encryptScheduleRegister out = encryptScheduleRegister s ∧ encryptDataRegister out = encryptDataRegister s ∧
    encryptRoundRegister out = BitVec.ofNat 64 (count + 1) ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.pc = encryptPC base (if count < 10 then 0x4e else 0x70) ∧
    (∀ p, OutsideRound s p → out.mem.cells p = s.mem.cells p) := by
  induction count with
  | zero => exact ⟨rfl, rfl, rfl, first, rfl, pc, fun _ _ => rfl⟩
  | succ n ih =>
    let round : Fin 10 := ⟨n, by omega⟩
    let prior := runEncryptRounds s n
    obtain ⟨previous, schedule, data, index, stack, cursor, frame⟩ := ih (by omega) (fun r hr => access r (by omega))
    have onLoop : prior.pc = encryptPC base 0x4e := by rw [cursor, if_pos (show n < 10 by omega)]
    obtain ⟨value, savedSchedule, savedData, next, afterSP, afterPC, afterFrame⟩ :=
      encrypt_round_effect base prior round onLoop aligned index (access round (Nat.lt_succ_self n))
    refine ⟨?_, savedSchedule.trans schedule, savedData.trans data, next, afterSP.trans stack, afterPC, ?_⟩
    · have address : encryptRoundKey prior round = scheduleAddress s (Fin.ofNat 11 (n + 1)) := by
        unfold encryptRoundKey scheduleAddress
        rw [show prior.reg 9#5 = encryptScheduleRegister s from schedule]
        change encryptScheduleRegister s + BitVec.ofNat 64 (64 * (n + 1)) =
          encryptScheduleRegister s + BitVec.ofNat 64 (64 * ((n + 1) % 11))
        rw [Nat.mod_eq_of_lt (show n + 1 < 11 by omega)]
      have key : readPlanesAt prior (encryptRoundKey prior round) = readSchedule s (Fin.ofNat 11 (n + 1)) := by
        rw [address]
        funext i
        apply read64_eq_of_cells
        intro j
        exact frame _ (apart (Fin.ofNat 11 (n + 1)) i j)
      change readPlanesAt (executeEncryptRound prior) (encryptDataRegister s) = _
      rw [← data, value, key, data, previous]
      rfl
    · intro p away
      have priorSafe : OutsideRound prior p := ⟨by rw [data]; exact away.buffer, by rw [stack]; exact away.stack⟩
      exact (afterFrame p priorSafe).trans (frame p away)

theorem encrypt_rounds_effect (base : BitVec 64) (s : CPU) (first : encryptRoundRegister s = 1#64)
    (pc : s.pc = encryptPC base 0x4e) (aligned : base.toNat % 2 = 0)
    (access : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds s r.val) r)
    (apart : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10) :
    let out := runEncryptRounds s count
    readPlanesAt out (encryptDataRegister s) =
      encryptRoundPrefix (readSchedule s) (readPlanesAt s (encryptDataRegister s)) count ∧
    encryptScheduleRegister out = encryptScheduleRegister s ∧ encryptDataRegister out = encryptDataRegister s ∧
    encryptRoundRegister out = BitVec.ofNat 64 (count + 1) ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.pc = encryptPC base (if count < 10 then 0x4e else 0x70) ∧
    (∀ p, OutsideRound s p → out.mem.cells p = s.mem.cells p) :=
  encrypt_round_prefix_effect base s first pc aligned apart count bound (fun r _ => access r)

end Crypto.AES128CTR.RISCV64
