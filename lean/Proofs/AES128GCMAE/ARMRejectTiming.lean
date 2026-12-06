import Proofs.AES128GCMAE.ARMScheduled
import Proofs.AES128GCMAE.ARMTrace

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedSchedule replay_linked)
open Crypto.Poly1305.ARM64 (localInstruction checkStraightLine_permitted)
open Crypto.Reference (gcmRequired)

private theorem rejection_allowed (under : Bool) : (rejectPath under).all localInstruction = true := by
  simp only [rejectPath, List.all_append, capacity_path_permitted, checkStraightLine_permitted reject_path_bound.2.2, Bool.and_self]

theorem reject_scheduled_public {base : Addr} (call : Invocation base) (env : call.Environment)
    (short : (entryCapacity call.cpu).toNat < gcmRequired call.plaintext) :
    let events := rejectionEvents base call.cpu.sp (call.cpu.readReg64 .lr) (call.cpu.readReg64 .x2)
      (call.cpu.readReg64 .x4) (entryCapacity call.cpu).toNat (entryCount call.cpu).toNat
    ∃ out, LinkedSchedule (imageAt base) env 0 call.cpu events out := by
  have test : (entryCapacity call.cpu).toNat < 40 + (entryCount call.cpu).toNat := by
    rw [input_count call]
    unfold gcmRequired at short
    omega
  have serial := rejection_public_trace base call.cpu (entry_access call) test call.pc call.live call.images.wrapper
  have run := replay_linked (imageAt := imageAt base) (routine := .wrapper) serial (rejection_allowed _)
  obtain ⟨out, scheduled, _, _⟩ := run.scheduled env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨out, by simpa only [call.pc] using scheduled⟩

theorem rejected_timing {base : Addr} (a b : Invocation base) (same : SamePublic a b)
    (envA : a.Environment) (envB : b.Environment) (short : (entryCapacity a.cpu).toNat < gcmRequired a.plaintext) :
    ∃ (events : List InstructionObservation) (outA outB : State),
      LinkedSchedule (imageAt base) envA 0 a.cpu events outA ∧ LinkedSchedule (imageAt base) envB 0 b.cpu events outB := by
  have shortB : (entryCapacity b.cpu).toNat < gcmRequired b.plaintext := by
    rw [← same.capacity]
    unfold gcmRequired at short ⊢
    rwa [← same.inputCount]
  obtain ⟨outA, runA⟩ := reject_scheduled_public a envA short
  obtain ⟨outB, runB⟩ := reject_scheduled_public b envB shortB
  have length : (entryCount a.cpu).toNat = (entryCount b.cpu).toNat :=
    (input_count a).trans (same.inputCount.trans (input_count b).symm)
  have matched : rejectionEvents base a.cpu.sp (a.cpu.readReg64 .lr) (a.cpu.readReg64 .x2)
      (a.cpu.readReg64 .x4) (entryCapacity a.cpu).toNat (entryCount a.cpu).toNat =
    rejectionEvents base b.cpu.sp (b.cpu.readReg64 .lr) (b.cpu.readReg64 .x2)
      (b.cpu.readReg64 .x4) (entryCapacity b.cpu).toNat (entryCount b.cpu).toNat := by
    rw [same.stack, same.registers .lr (by simp), same.registers .x2 (by simp),
      same.registers .x4 (by simp), same.capacity, length]
  rw [← matched] at runB
  exact ⟨_, outA, outB, runA, runB⟩

end Crypto.AES128GCMAE.ARM64
