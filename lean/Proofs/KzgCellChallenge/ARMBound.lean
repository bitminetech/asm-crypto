import Proofs.KzgCellChallenge.ARMChildTrace
import Proofs.ARM64.ImportedSerialContract

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length restoreCode)

theorem commitment_events_count (s : State) (m : Nat) :
    (commitmentLoopEvents s m).length = 13 * m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [commitmentLoopEvents, List.length_append, decodedEvents_length, ih]
    change 13 * n + 2 + 11 = 13 * (n + 1)
    omega

theorem payload_events_count (s : State) (n : Nat) : (payloadEvents s n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [payloadEvents, List.length_append, decodedEvents_length, ih]
    change 4 * n + 4 = 4 * (n + 1)
    omega

theorem record_events_count (s : State) (n : Nat) :
    (recordLoopEvents s n).length = 536 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [recordLoopEvents, recordBodyEvents, List.length_append, decodedEvents_length, ih,
      payload_events_count]
    change 536 * n + 2 + (10 + 4 * 128 + 3 + 9) = 536 * (n + 1)
    omega

theorem transcript_events_count (s : State) (m n : Nat) :
    (transcriptEvents s m n).length = 30 + 13 * m + 536 * n := by
  simp only [transcriptEvents, List.length_append, decodedEvents_length, commitment_events_count, record_events_count]
  change 25 + 13 * m + 2 + 1 + 536 * n + 2 = 30 + 13 * m + 536 * n
  omega

theorem call_events_count (site : CallSite) (image : Image) (s : State) :
    (callEvents site image s).length = 3 := by
  simp only [callEvents, List.length_append, decodedEvents_length, List.length_singleton]
  rfl

noncomputable def hashBound (image : Image) (base : Word) (s : State) (args : Inputs) : Nat :=
  if image.fast then
    Accelerated.budget (shaBase image base) (s.sp - 96#64) (s.readReg64 .x2)
      (args.digest (s.readReg64 .x2)).base (base + 308#64) args.sha.bytes.size
  else 512 + 4000 * ((args.sha.bytes.size + 8) / 64 + 1)

noncomputable def instructionBound (image : Image) (base : Word) (s : State) (args : Inputs) : Nat :=
  30 + 13 * args.commitments.size + 536 * args.entries.size + 3 +
    hashBound image base s args + 3 + 247 + 7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem whole_trace_count {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed before : State} {head sha args digest : List InstructionObservation}
    {hash : HashPath c transcript hashed head sha} (run : BeforeReturn hash before args digest) :
    ((((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before).length ≤
      instructionBound image base c.cpu c.args := by
  have limit : sha.length ≤ hashBound image base c.cpu c.args := by
    cases hash.run with
    | scalar slow _ result =>
      simp only [hashBound, slow, Bool.false_eq_true, if_false]
      rw [serial_observed_length _ _ _ _ result.trace]
      have length : c.args.sha.bytes.size < 2 ^ 64 := by have := c.geometry.shaLength; omega
      have bound := whole_call_code_bound (BitVec.ofNat 64 c.args.sha.bytes.size)
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt length] using bound
    | sha fast proj _ ran =>
      have regs := hash_regs hash.ready
      have ret : (CallSite.hash.entry image base transcript).readReg64 .lr = base + 308#64 := rfl
      rw [proj] at regs ret
      simp only [List.length_map, hashBound, fast, if_true]
      exact le_of_eq (Accelerated.count ran.hash regs.2.2.2.2 regs.1 regs.2.1 ret rfl)
  have digestBound := run.digestRun.bounded
  simp only [List.length_append, hash.preparationTrace, transcript_events_count, call_events_count,
    run.wrapperTrace, decodedEvents_length]
  change 30 + 13 * c.args.commitments.size + 536 * c.args.entries.size + 3 +
    sha.length + 3 + digest.length + 7 ≤ _
  unfold instructionBound
  omega

end Crypto.Kzg.CellChallenge.ARM64
