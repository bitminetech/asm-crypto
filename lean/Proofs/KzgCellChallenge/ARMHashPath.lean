import Proofs.KzgCellChallenge.ARMHashResources
import Proofs.KzgCellChallenge.ARMChildren
import Proofs.KzgChallenge.ARMCallees
import Proofs.KzgChallenge.ARMMemory

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ShaCallResult)

structure HashPath {image : Image} {base : Word} (c : Invocation image base)
    (transcript hashed : State) (front trace : List InstructionObservation) : Prop where
  ready : TranscriptBuilt c transcript
  startup : LinkedExecution (text image base) c.cpu front (CallSite.hash.entry image base transcript)
  preparationTrace : front = transcriptEvents c.cpu c.args.commitments.size c.args.entries.size ++ callEvents .hash image transcript
  linked : LinkedExecution (text image base) (CallSite.hash.entry image base transcript) trace hashed
  call : ShaCallResult (shaBase image base) (CallSite.hash.entry image base transcript) hashed c.args.sha trace
  value : Crypto.Kzg.FrFromDigest.digestAt hashed.mem (c.args.digest (c.cpu.readReg64 .x2)).base =
    (Crypto.Reference.sha256 c.args.sha).2

theorem run_hash_path {image : Image} {base : Word} (c : Invocation image base) :
    ∃ transcript hashed front trace, HashPath c transcript hashed front trace := by
  obtain ⟨before, head, path, ready, loaded, headTrace⟩ := build_transcript c
  obtain ⟨setup, called, setupTrace⟩ := wrapper_call .hash before ready.pc loaded ready.running
  have code := path.keeps_code (c.load .sha)
  have resources := hash_resources ready code
  have atEntry : (CallSite.hash.entry image base before).pc = shaBase image base := rfl
  have live : (CallSite.hash.entry image base before).status = .Running := ready.running
  have work : TranscriptOutput (CallSite.hash.entry image base before).mem
      ((CallSite.hash.entry image base before).readReg64 .x0) c.args := by
    rw [(hash_regs ready).1]
    exact ready.bytes
  obtain ⟨hashed, events, result⟩ := hash_body c.args _ _ atEntry live c.geometry.shaLength work resources
  have value := Crypto.Kzg.Challenge.ARM64.digest_from_memory _ _ _ result.digest
  rw [(hash_regs ready).2.1] at value
  exact ⟨before, hashed, head ++ setup, events,
    ⟨ready, path.append called, by rw [headTrace, setupTrace], sha_in_linked_image result, result, value⟩⟩

theorem HashPath.wrapper_and_sha {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (path : HashPath c transcript hashed front trace) :
    LinkedExecution (text image base) c.cpu (front ++ trace) hashed := path.startup.append path.linked

theorem HashPath.exitPC {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (path : HashPath c transcript hashed front trace) : hashed.pc = base + 308#64 := path.call.returnAddress

theorem HashPath.digest_arguments {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed : State} {front trace : List InstructionObservation}
    (path : HashPath c transcript hashed front trace) :
    let entry := CallSite.digest.entry image base hashed
    entry.readReg64 .x0 = c.cpu.readReg64 .x0 ∧
      entry.readReg64 .x1 = (c.args.digest (c.cpu.readReg64 .x2)).base ∧
      entry.sp = c.cpu.sp - 96#64 ∧ entry.status = .Running := by
  have r := hash_regs path.ready
  have result : hashed.readReg64 .x19 = (CallSite.hash.entry image base transcript).readReg64 .x19 :=
    congrFun path.call.abi.nonvolatile ⟨1, by decide⟩
  have cursor : hashed.readReg64 .x24 = (CallSite.hash.entry image base transcript).readReg64 .x24 :=
    congrFun path.call.abi.nonvolatile ⟨6, by decide⟩
  exact ⟨result.trans r.2.2.1, cursor.trans r.2.2.2.1, path.call.abi.stack.trans r.2.2.2.2, path.call.running⟩

end Crypto.Kzg.CellChallenge.ARM64
