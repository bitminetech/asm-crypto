import Proofs.KzgFft.ARMFragments

namespace Crypto.Kzg.Fft.ARM64
open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation PureOperation LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (localInstruction sequential local_running_before linear_pc)

set_option maxHeartbeats 2500000

theorem left_shift (dst src byReg : Arm64.Reg) :
    PureOperation (.dataProc2 .W64 .LSLV dst src byReg) where
  noAccess := by intro s; simp [dataAccesses]
  keepsMemory := by intro s; cases dst <;> rfl
  projects := by intro s; cases s; cases dst <;> rfl
  keepsPlatform := by intro s; cases s; cases dst <;> rfl

theorem shift_step {i : Instr} (allowed : shift i = true) :
    Operation i ∧ ∀ s : State, (execute i s).status = s.status ∧ (execute i s).pc = s.pc + 4#64 := by
  unfold shift at allowed
  split at allowed
  · exact ⟨.pure (PureOperation.variableShiftRight64 _ _ _), fun _ => ⟨rfl,rfl⟩⟩
  · exact ⟨.pure (left_shift _ _ _), fun _ => ⟨rfl,rfl⟩⟩
  · contradiction

variable {off : Nat} {s : State} {ops : List Instr}

theorem before (checked : linearCheck off ops = true) (live : (runDecoded ops s).status = .Running) :
    s.status = .Running := by
  induction ops generalizing s off with
  | nil => exact live
  | cons i tail ih =>
    simp only [linearCheck,Bool.and_eq_true,Bool.or_eq_true] at checked
    have next := ih (s := execute i s) checked.2 live
    rcases checked.1.1.2 with localOK | sh
    · exact local_running_before i localOK s next
    · exact ((shift_step sh).2 s).1.symm.trans next

theorem segment {Image : Type} {imageAt : Image → Arm64.Program} {r : Image} {base : BitVec 64}
    (entry : imageAt r = wrapper base) (checked : linearCheck off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (imageAt r).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution imageAt s (decodedEvents ops s) (runDecoded ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s live
  | cons i tail ih =>
    have initial := before checked live
    simp only [linearCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded,fit⟩,allowed⟩,linear⟩,rest⟩ := checked
    have good : Operation i := allowed.elim Operation.localStep (fun h => (shift_step h).1)
    have site : (imageAt r).fetch s.pc = some i := by
      rw [entry]
      change (((wrapper base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
      rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
      exact decoded
    have fetched := loaded_fetch_of_fetch loaded site
    have next := before (s := execute i s) rest live
    refine .step (routine := r) good initial site fetched ?_
    cases tail with
    | nil => exact .nil _ next
    | cons j tail =>
      have moved : (execute i s).pc = s.pc + 4#64 := by
        rcases linear with ((empty | seq) | sh)
        · contradiction
        · exact linear_pc _ seq s next
        · exact ((shift_step sh).2 s).2
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at moved
      have first : LinkedExecution imageAt s [instructionObservation i s] (execute i s) :=
        .step (routine := r) good initial site fetched (.nil _ next)
      exact ih rest moved (first.keeps_code loaded) live

#print axioms segment
end Crypto.Kzg.Fft.ARM64
