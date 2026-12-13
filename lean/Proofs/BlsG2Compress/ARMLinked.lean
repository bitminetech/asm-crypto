import Proofs.BlsG2Compress.ARMDispatch
import Proofs.BlsG2Affine.ARMLinked
import Proofs.BlsFpToBytes.ARMStandardPath
import Proofs.BlsFp2SignBit.ARMStandardPath
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (Instr Program State)
open Crypto.ARM64.Imported (InstructionObservation address_delta instructionObservation loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay call_state checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)

abbrev AffineImage := Crypto.BlsG2Affine.ARM64.Image
abbrev BytesImage := Crypto.BlsFpToBytes.ARM64.StandardCall.Image
abbrev SignImage := Crypto.BlsFp2SignBit.ARM64.StandardCall.Image

def Callee.base (callee : Callee) (base : Word) : Word := base + BitVec.ofInt 64 callee.delta

inductive Image where
  | wrapper
  | affine (image : AffineImage)
  | toBytes (image : BytesImage)
  | signBit (image : SignImage)

def imageAt (base : Word) : Image → Program
  | .wrapper => loadedProgram base
  | .affine i => Crypto.BlsG2Affine.ARM64.imageAt (Callee.affine.base base) i
  | .toBytes i => Crypto.BlsFpToBytes.ARM64.StandardCall.imageAt (Callee.toHigh.base base) i
  | .signBit i => Crypto.BlsFp2SignBit.ARM64.StandardCall.imageAt (Callee.signBit.base base) i

theorem equal_bytes_target (base : Word) :
    Callee.toHigh.base base = Callee.toLow.base base := rfl

private theorem embed {Child : Type} {images : Child → Program} {base : Word}
    (inject : Child → Image) (same : ∀ i, imageAt base (inject i) = images i) {s t : State} {events}
    (run : LinkedExecution images s events t) : LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step _ _ _ routine _ allowed live site fetched _ next =>
    exact .step (routine := inject routine) allowed live (by rwa [same]) (by rwa [same]) next

theorem embed_affine {base : Word} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsG2Affine.ARM64.imageAt (Callee.affine.base base)) s events t) :
    LinkedExecution (imageAt base) s events t := embed .affine (fun _ => rfl) run

theorem embed_to_bytes {base : Word} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsFpToBytes.ARM64.StandardCall.imageAt (Callee.toHigh.base base)) s events t) :
    LinkedExecution (imageAt base) s events t := embed .toBytes (fun _ => rfl) run

theorem embed_sign_bit {base : Word} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsFp2SignBit.ARM64.StandardCall.imageAt (Callee.signBit.base base)) s events t) :
    LinkedExecution (imageAt base) s events t := embed .signBit (fun _ => rfl) run

theorem entry_decodes : checkStraightLine loadedProgram 0 entry = true := by decide +kernel

theorem emit_decodes : checkStraightLine loadedProgram 176 emit = true := by decide +kernel

theorem finish_decodes : checkStraightLine loadedProgram 200 finish = true := by decide +kernel

theorem wrapper_segment {base : Word} {s : State} {offset : Nat} {code : List Instr}
    (decodes : checkStraightLine loadedProgram offset code = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (loaded : (loadedProgram base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    ∃ events, Replay (loadedProgram base) s code events (runDecoded code s) ∧
      LinkedExecution (imageAt base) s events (runDecoded code s) := by
  obtain ⟨events, path⟩ := fragment_replay decodes pc loaded live
  exact ⟨events, path, replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path (checkStraightLine_permitted decodes)⟩

def invokeEvents (child : Callee) (s : State) : List InstructionObservation :=
  decodedEvents child.arguments s ++ [instructionObservation (call child) (runDecoded child.arguments s)]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 3000000 in
theorem invoke_segment {base : Word} (child : Callee) {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 (child.offset - 8))
    (loaded : (loadedProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (invokeEvents child s) (entered child s) := by
  let args := runDecoded child.arguments s
  have facts := prepare_effect child s
  have decoded := (call_sites child).1
  obtain ⟨events, schedule⟩ := fragment_replay decoded pc loaded (facts.live.trans live)
  have preserved := schedule.keeps_code (checkStraightLine_permitted decoded) loaded
  have atCall : args.pc = base + BitVec.ofNat 64 child.offset := by
    have fit : child.offset - 8 + 8 = child.offset := by cases child <;> decide
    change (runDecoded child.arguments s).pc = _
    rw [facts.pc, pc, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      ← BitVec.ofNat_add, fit]
  have fits : child.offset < 2^64 := by cases child <;> decide
  have offset : (args.pc - base).toNat = child.offset := by
    rw [atCall, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (loadedProgram base).fetch args.pc = some (call child) := by
    change (((loadedProgram base).readWordOff (args.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact (call_sites child).2
  have running : (entered child s).status = .Running := (entered_effect child base s pc).live.trans live
  have edge : LinkedExecution (imageAt base) args [instructionObservation (call child) args] (entered child s) := by
    exact .step (routine := Image.wrapper) (.call _) (facts.live.trans live) declared
      (loaded_fetch_of_fetch preserved declared) (.nil _ running)
  unfold invokeEvents
  rw [← replay_observes schedule]
  exact (replay_linked (imageAt := imageAt base) (routine := Image.wrapper) schedule
    (checkStraightLine_permitted decoded)).append edge

private theorem prepare_obs (child : Callee) (s : State) :
    decodedEvents child.arguments s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  cases child <;>
    simp [Callee.arguments, prepareAffine, prepareHigh, prepareLow, prepareSign, decodedEvents,
      instructionObservation, Crypto.ARM64.Imported.dataAccesses, Crypto.Poly1305.ARM64.addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
      State.advancePC, State.writeReg64, BitVec.add_assoc]

theorem invoke_public (child : Callee) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    invokeEvents child s = invokeEvents child t := by
  have start := prepare_effect child s
  have stop := prepare_effect child t
  have branch : instructionObservation (call child) (runDecoded child.arguments s) =
      instructionObservation (call child) (runDecoded child.arguments t) :=
    Crypto.AES128CTR.ARM64.call_observation_public _ (by rw [start.pc, stop.pc, pc])
      (start.stack.trans (sp.trans stop.stack.symm))
  simp only [invokeEvents, prepare_obs, branch, pc, sp]

end Crypto.BlsG2Compress.ARM64
