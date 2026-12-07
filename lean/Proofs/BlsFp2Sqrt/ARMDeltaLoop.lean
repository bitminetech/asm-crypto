import Proofs.BlsFp2Sqrt.ARMDeltaStep
import Proofs.BlsG1Double.SelectMemory
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.BlsFp2Mul (read_field_written fieldRegion)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def deltaLoop (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded selectDelta (deltaLoop s n)

def deltaSelection (s : State) (i : Nat) : BitVec 64 :=
  s.mem.read64 ((if s.pstate.z then s.readReg64 .x13 else s.readReg64 .x14) + BitVec.ofNat 64 (8 * i))

def deltaMem (s : State) (n : Nat) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords s.mem (s.readReg64 .x14) (deltaSelection s) n

structure DeltaRights (s : State) : Prop where
  source : (fieldRegion (s.readReg64 .x13)).Valid
  target : (fieldRegion (s.readReg64 .x14)).Valid
  separate : (fieldRegion (s.readReg64 .x14)).Disjoint (fieldRegion (s.readReg64 .x13))
  readSource : ∀ i : Fin 6, s.mem.canRead (s.readReg64 .x13 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  readTarget : ∀ i : Fin 6, s.mem.canRead (s.readReg64 .x14 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writeTarget : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x14 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure DeltaRun (s t : State) (n : Nat) : Prop where
  memory : t.mem = deltaMem s n
  source : t.readReg64 .x13 = s.readReg64 .x13 + BitVec.ofNat 64 (8 * n)
  target : t.readReg64 .x14 = s.readReg64 .x14 + BitVec.ofNat 64 (8 * n)
  counter : t.readReg64 .x16 = BitVec.ofNat 64 (6 - n)
  sp : t.sp = s.sp
  live : t.status = s.status
  flags : t.pstate = s.pstate
  pc : t.pc = if n = 6 then s.pc + 24#64 else s.pc

theorem delta_rights {s t : State} {n : Nat} (grants : DeltaRights s)
    (progress : DeltaRun s t n) (next : n < 6) :
    t.mem.canRead (t.readReg64 .x13) 8 = true ∧
    t.mem.canRead (t.readReg64 .x14) 8 = true ∧
    t.mem.canWrite (t.readReg64 .x14) 8 = true := by
  rw [progress.memory, progress.source, progress.target, deltaMem, writeWords_canWrite]
  exact ⟨writeWords_canRead _ _ _ _ _ _ (grants.readSource ⟨n, next⟩),
    writeWords_canRead _ _ _ _ _ _ (grants.readTarget ⟨n, next⟩),
    grants.writeTarget ⟨n, next⟩⟩

private theorem old_limb (s : State) (n : Nat) (grants : DeltaRights s) (next : n < 6) :
    (deltaMem s n).read64 ((if s.pstate.z then s.readReg64 .x13 else s.readReg64 .x14) +
      BitVec.ofNat 64 (8*n)) = deltaSelection s n := by
  unfold deltaMem deltaSelection
  cases choose : s.pstate.z <;> simp only [choose, Bool.false_eq_true, if_false, if_true]
  · exact later_read _ _ _ _ _ _ 6 grants.target grants.target (.inl rfl) (Nat.le_refl n) next
  · exact later_read _ _ _ _ _ _ 6 grants.target grants.source (.inr grants.separate) (Nat.le_refl n) next

theorem delta_loop_effect (s : State) (n : Nat) (bound : n ≤ 6)
    (counter : s.readReg64 .x16 = 6#64) (grants : DeltaRights s) :
    DeltaRun s (deltaLoop s n) n := by
  induction n with
  | zero =>
    exact ⟨rfl, by simp [deltaLoop], by simp [deltaLoop], counter, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let t := deltaLoop s n
    have prev := ih (by omega)
    obtain ⟨left, target, write⟩ := delta_rights grants prev (by omega)
    have step := delta_step t left target write
    have value : deltaWord t = deltaSelection s n := by
      rw [deltaWord, prev.flags, prev.memory, prev.source, prev.target]
      have fromSource : ∀ p : Bool, (if p then (deltaMem s n).read64
          (s.readReg64 .x13 + BitVec.ofNat 64 (8*n)) else (deltaMem s n).read64
          (s.readReg64 .x14 + BitVec.ofNat 64 (8*n))) =
          (deltaMem s n).read64 ((if p then s.readReg64 .x13 else s.readReg64 .x14) + BitVec.ofNat 64 (8*n)) := by
        intro p
        cases p <;> rfl
      rw [fromSource]
      exact old_limb s n grants (by omega)
    change DeltaRun s (runDecoded selectDelta t) (n+1)
    rw [step]
    refine ⟨?_, ?_, ?_, ?_, prev.sp, prev.live, prev.flags, ?_⟩
    · change t.mem.write64 (t.readReg64 .x14) (deltaWord t) = _
      rw [prev.memory, prev.target, value]
      rfl
    · change t.readReg64 .x13 + 8#64 = _
      rw [prev.source, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · change t.readReg64 .x14 + 8#64 = _
      rw [prev.target, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · change t.readReg64 .x16 - 1#64 = _
      rw [prev.counter]
      have dec : 6 - n = (6 - (n+1)) + 1 := by omega
      rw [dec, BitVec.ofNat_add]
      bv_omega
    · change (if t.readReg64 .x16 = 1#64 then t.pc + 24#64 else t.pc) = _
      rw [prev.counter, prev.pc, if_neg (by omega : n ≠ 6)]
      have final : BitVec.ofNat 64 (6 - n) = 1#64 ↔ n + 1 = 6 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change 6 - n = 1 ↔ n + 1 = 6
        omega
      by_cases last : n + 1 = 6
      · rw [if_pos (final.mpr last), if_pos last]
      · rw [if_neg (fun h => last (final.mp h)), if_neg last]

theorem delta_value (s : State) :
    readWords (deltaMem s 6) (s.readReg64 .x14) =
      readWords s.mem (if s.pstate.z then s.readReg64 .x13 else s.readReg64 .x14) := by
  change readWords (Crypto.HMACSHA256.ARM64.writeWords s.mem (s.readReg64 .x14)
    (deltaSelection s) 6) (s.readReg64 .x14) = _
  have stored : deltaMem s 6 =
      writeWords s.mem (s.readReg64 .x14)
        (readWords s.mem (if s.pstate.z then s.readReg64 .x13 else s.readReg64 .x14)) := by
    unfold deltaMem writeWords deltaSelection
    simp (config := {decide := true}) [Crypto.HMACSHA256.ARM64.writeWords, nthWord, readWords]
  change readWords (deltaMem s 6) (s.readReg64 .x14) = _
  rw [stored]
  exact read_field_written _ _ _

end Crypto.BlsFp2Sqrt.ARM64
