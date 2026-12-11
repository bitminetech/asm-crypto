import Proofs.BlsFpCanonical.ARMStandardTrace
import Proofs.BlsFp2Sgn0.ARMEntry
import Proofs.BlsFpCanonical.ARMPath
import Proofs.BlsFpCanonical.ARMTrace

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation loaded_fetch_of_fetch runDecoded address_delta)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFpCanonical.ARM64.StandardCall (replay_observes)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

inductive Image where
  | wrapper
  | canonical (image : Crypto.BlsFpCanonical.ARM64.StandardCall.Image)

def imageAt (base : Word) : Image → Arm64.Program
  | .wrapper => routineImage arm64Instructions base
  | .canonical image => Crypto.BlsFpCanonical.ARM64.StandardCall.imageAt (canonicalBase base) image

private theorem canonical_image (base : Word) (image : Crypto.BlsFpCanonical.ARM64.StandardCall.Image) :
    imageAt base (Image.canonical image) = Crypto.BlsFpCanonical.ARM64.StandardCall.imageAt (canonicalBase base) image := rfl

theorem lift_canonical {base : Word} {s t : State} {seen : List InstructionObservation}
    (path : LinkedExecution (Crypto.BlsFpCanonical.ARM64.StandardCall.imageAt (canonicalBase base)) s seen t) :
    LinkedExecution (imageAt base) s seen t := by
  induction path with
  | nil _ live => exact .nil _ live
  | @step before out op image events allowed running fetch loaded tail ih =>
    exact LinkedExecution.step (imageAt := imageAt base) (routine := Image.canonical image)
      allowed running (by rwa [canonical_image]) (by rwa [canonical_image]) ih

private theorem fragment {base : Word} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine (routineImage arm64Instructions) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    ∃ seen, seen.length = code.length ∧ seen = decodedEvents code s ∧ LinkedExecution (imageAt base) s seen (runDecoded code s) := by
  have loadedExact : (routineImage arm64Instructions base).CodeLoaded s.mem := loaded
  obtain ⟨seen, replay⟩ := @fragment_replay arm64Instructions base s off code checked pc loadedExact live
  exact ⟨seen, replay.event_count, replay_observes replay, replay_linked (imageAt := imageAt base) (routine := .wrapper)
    replay (checkStraightLine_permitted checked)⟩

theorem first_fragment {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded beforeFirst s).status = .Running) :
    ∃ seen, seen.length = beforeFirst.length ∧ seen = decodedEvents beforeFirst s ∧ LinkedExecution (imageAt base) s seen (runDecoded beforeFirst s) :=
  fragment (off := 0) (by decide +kernel) (by simpa using pc) loaded live

theorem second_fragment {base : Word} {s : State} (pc : s.pc = base + 52#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded beforeSecond s).status = .Running) :
    ∃ seen, seen.length = beforeSecond.length ∧ seen = decodedEvents beforeSecond s ∧ LinkedExecution (imageAt base) s seen (runDecoded beforeSecond s) :=
  fragment (off := 52) (by decide +kernel) pc loaded live

theorem emit_fragment {base : Word} {s : State} (pc : s.pc = base + 124#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded emit s).status = .Running) :
    ∃ seen, seen.length = emit.length ∧ seen = decodedEvents emit s ∧ LinkedExecution (imageAt base) s seen (runDecoded emit s) :=
  fragment (off := 124) (by decide +kernel) pc loaded live

theorem return_fragment {base : Word} {s : State} (pc : s.pc = base + 140#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded epilogue s).status = .Running) :
    ∃ seen, seen.length = epilogue.length ∧ seen = decodedEvents epilogue s ∧
      LinkedExecution (imageAt base) s seen (runDecoded epilogue s) :=
  fragment (off := 140) (by decide +kernel) pc loaded live

private theorem call_path {base : Word} {s : State} {off : Nat} {disp : Word}
    (instruction : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) off = some (.bl disp))
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (offset : (BitVec.ofNat 64 off).toNat = off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl disp) s] (runDecoded [.bl disp] s) := by
  have decoded : (imageAt base .wrapper).fetch s.pc = some (.bl disp) := by
    change (((routineImage arm64Instructions base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [pc, address_delta, offset]
    exact instruction
  exact .step (routine := .wrapper) (.call disp) live decoded (loaded_fetch_of_fetch loaded decoded) (.nil _ live)

theorem first_call_path {base : Word} {s : State}
    (pc : s.pc = base + 48#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation firstCall s] (runDecoded [firstCall] s) :=
  call_path (off := 48) (by decide +kernel) pc rfl loaded live

theorem second_call_path {base : Word} {s : State}
    (pc : s.pc = base + 120#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation secondCall s] (runDecoded [secondCall] s) :=
  call_path (off := 120) (by decide +kernel) pc rfl loaded live

end Crypto.BlsFp2Sgn0.ARM64
