import Proofs.BlsG1InSubgroup.ARMLinked
import Proofs.BlsFpMul.ARMStandardTransport

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

namespace FieldMul

open Crypto.BlsFpMul.ARM64 (tableInput stagedCode)
open Crypto.BlsFpMul.ARM64.StandardCall
open Crypto.BlsFpMul.ARM64.StandardTrace (publicArgs)

theorem paired {base : Word} (a b : Call (productBase base))
    (same : PublicRegisters (publicArgs .entry) a.cpu b.cpu) :
    ∃ events, events.length = 456 ∧
      LinkedExecution (wrapperImageAt base) a.cpu events (run a.cpu) ∧
      LinkedExecution (wrapperImageAt base) b.cpu events (run b.cpu) ∧
      CallResult a (run a.cpu) ∧ CallResult b (run b.cpu) := by
  obtain ⟨resultA, factsA⟩ := callSerialFacts a
  obtain ⟨resultB, factsB⟩ := callSerialFacts b
  obtain ⟨eventsA, pathA⟩ := pathOfCall a factsA.running
  obtain ⟨eventsB, pathB⟩ := pathOfCall b factsB.running
  have sameTrace := Crypto.BlsFpMul.ARM64.StandardPublic.public_trace pathA pathB same
  have runA := replay_linked (imageAt := wrapperImageAt base) (routine := .product) pathA allowedCode
  have runB := replay_linked (imageAt := wrapperImageAt base) (routine := .product) pathB allowedCode
  exact ⟨eventsA, by rw [pathA.event_count, stepCount], runA, sameTrace.symm ▸ runB,
    transportCall a factsA rfl (fun _ _ => rfl), transportCall b factsB rfl (fun _ _ => rfl)⟩

end FieldMul

namespace FieldAdd

open Crypto.BlsFpAdd.ARM64.Standard
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)

theorem paired {base : Word} (a b : Call (sumBase base))
    (same : PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu) :
    ∃ events, events.length = 39 ∧
      LinkedExecution (wrapperImageAt base) a.cpu events (runDecoded fullCode a.cpu) ∧
      LinkedExecution (wrapperImageAt base) b.cpu events (runDecoded fullCode b.cpu) ∧
      SerialResult a (runDecoded fullCode a.cpu) ∧ SerialResult b (runDecoded fullCode b.cpu) := by
  obtain ⟨eventsA, pathA⟩ := native_path a
  obtain ⟨eventsB, pathB⟩ := native_path b
  have sameTrace := public_trace pathA pathB same
  have runA := replay_linked (imageAt := wrapperImageAt base) (routine := .sum) pathA straight_line
  have runB := replay_linked (imageAt := wrapperImageAt base) (routine := .sum) pathB straight_line
  exact ⟨eventsA, by rw [pathA.event_count]; decide +kernel, runA, sameTrace.symm ▸ runB,
    serial_result a, serial_result b⟩

end FieldAdd

end Crypto.BlsG1InSubgroup.ARM64
