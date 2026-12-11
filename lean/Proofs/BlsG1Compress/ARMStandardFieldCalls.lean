import Proofs.BlsFpToBytes.ARMStandardTrace
import Proofs.BlsFpSignBit.ARMStandardTrace
import Proofs.BlsG1Compress.ARMLinked

/-! Compose the two existing field encoders as linked native children of G1 compression. -/

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (Words)

private def compressEvents {base : Word} (c : Invocation base)
    (first setup mul keep encode exit : List InstructionObservation) : List InstructionObservation :=
  first ++ [instructionObservation call (entered c.cpu)] ++
    (setup ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.StandardCall.call
      (Crypto.BlsFpCanonical.ARM64.StandardCall.entered c.child.cpu)] ++ mul ++ keep) ++ encode ++ exit

set_option maxRecDepth 17000 in
set_option maxHeartbeats 8000000 in
theorem compress_pair {base : Word} (a b : Invocation base) (same : SamePublic a b) :
    ∃ events, events.length ≤ 520 ∧
      LinkedExecution (imageAt base) a.cpu events (finished a) ∧
      LinkedExecution (imageAt base) b.cpu events (finished b) ∧
      Result a (finished a) ∧ Result b (finished b) := by
  obtain ⟨setupA, mulA, keepA, nestedA, resultA, w, memA⟩ := a.child_path
  obtain ⟨setupB, mulB, keepB, nestedB, resultB, v, memB⟩ := b.child_path
  have memoryA := a.nested_memory memA
  have memoryB := b.nested_memory memB
  have encodedA := Invocation.encode_result resultA memoryA
  have encodedB := Invocation.encode_result resultB memoryB
  have retA := Invocation.return_facts resultA memoryA encodedA
  have retB := Invocation.return_facts resultB memoryB encodedB
  obtain ⟨firstA, editA, exitA, pathA⟩ := a.native_path nestedA resultA encodedA retA
  obtain ⟨firstB, editB, exitB, pathB⟩ := b.native_path nestedB resultB encodedB retB
  let events := compressEvents a firstA setupA mulA keepA editA exitA
  have common : events = compressEvents b firstB setupB mulB keepB editB exitB :=
    public_trace same pathA pathB resultA resultB memoryA memoryB encodedA encodedB retA retB
  refine ⟨events, ?_, pathA.linked, ?_, serial_result resultA encodedA retA memoryA,
    serial_result resultB encodedB retB memoryB⟩
  · change (compressEvents a firstA setupA mulA keepA editA exitA).length ≤ 520
    simp only [compressEvents, List.length_append, List.length_singleton, pathA.entryProof.event_count,
      pathA.child.entry.event_count, pathA.child.multiply.event_count, pathA.child.tail.event_count,
      pathA.encoding.event_count, pathA.tail.event_count]
    rw [Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
    decide +kernel
  · rw [common]
    exact pathB.linked

end Crypto.BlsFpToBytes.ARM64.StandardCall

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (Words)

private def compressEvents {base : Word} (c : Invocation base)
    (first setup mul keep encode exit : List InstructionObservation) : List InstructionObservation :=
  first ++ [instructionObservation call (entered c.cpu)] ++
    (setup ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.StandardCall.call
      (Crypto.BlsFpCanonical.ARM64.StandardCall.entered c.child.cpu)] ++ mul ++ keep) ++ encode ++ exit

set_option maxRecDepth 17000 in
set_option maxHeartbeats 8000000 in
theorem compress_pair {base : Word} (a b : Invocation base) (same : SamePublic a b) :
    ∃ events, events.length ≤ 520 ∧
      LinkedExecution (imageAt base) a.cpu events (finished a) ∧
      LinkedExecution (imageAt base) b.cpu events (finished b) ∧
      Result a (finished a) ∧ Result b (finished b) := by
  obtain ⟨setupA, mulA, keepA, nestedA, resultA, w, memA⟩ := a.child_path
  obtain ⟨setupB, mulB, keepB, nestedB, resultB, v, memB⟩ := b.child_path
  have memoryA := a.nested_memory memA
  have memoryB := b.nested_memory memB
  have encodedA := Invocation.sign_result resultA memoryA
  have encodedB := Invocation.sign_result resultB memoryB
  have retA := Invocation.return_facts resultA memoryA encodedA
  have retB := Invocation.return_facts resultB memoryB encodedB
  obtain ⟨firstA, editA, exitA, pathA⟩ := a.native_path nestedA resultA encodedA retA
  obtain ⟨firstB, editB, exitB, pathB⟩ := b.native_path nestedB resultB encodedB retB
  let events := compressEvents a firstA setupA mulA keepA editA exitA
  have common : events = compressEvents b firstB setupB mulB keepB editB exitB :=
    public_trace same pathA pathB resultA resultB memoryA memoryB encodedA encodedB retA retB
  refine ⟨events, ?_, pathA.linked, ?_, serial_result resultA encodedA retA memoryA,
    serial_result resultB encodedB retB memoryB⟩
  · change (compressEvents a firstA setupA mulA keepA editA exitA).length ≤ 520
    simp only [compressEvents, List.length_append, List.length_singleton, pathA.entryProof.event_count,
      pathA.child.entry.event_count, pathA.child.multiply.event_count, pathA.child.tail.event_count,
      pathA.encoding.event_count, pathA.tail.event_count]
    rw [Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
    decide +kernel
  · rw [common]
    exact pathB.linked

end Crypto.BlsFpSignBit.ARM64.StandardCall
