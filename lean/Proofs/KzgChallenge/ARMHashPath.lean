import Proofs.KzgChallenge.ARMHashEntry
import Proofs.KzgChallenge.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (ShaResources ShaCallResult saveCode decodedEvents)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

def beforeHash (image : Image) (outBlob : State) : List InstructionObservation :=
  decodedEvents Fragment.blobTail.instructions outBlob ++ [
    instructionObservation (CallSite.instruction image .hash)
      (argumentState (committed outBlob) .x22)]

def startEvents (s : State) : List InstructionObservation :=
  (decodedEvents Fragment.enter.instructions s ++ decodedEvents Fragment.capacity.instructions (framed s)) ++
    decodedEvents Fragment.entry.instructions (accepted s)

def beforeBlob (s : State) : List InstructionObservation :=
  startEvents s ++
    blobObservations (blobStart s).pc (blobStart s).sp
      ((blobStart s).readReg64 .x11) ((blobStart s).readReg64 .x10) 8192 8192

structure HashPath {image : Image} {base : Word} (c : Invocation image base)
    (outBlob out : State) (wrapper hashTrace : List InstructionObservation) : Prop where
  copy : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192
  prepare : LinkedExecution (text image base) c.cpu wrapper (hashEntry image base outBlob)
  prepareLength : wrapper.length = 32809
  prepareTrace : wrapper = beforeBlob c.cpu ++ beforeHash image outBlob
  preparePlatform : RegisterFrame keepPlatformRegister c.cpu (hashEntry image base outBlob)
  hash : LinkedExecution (text image base) (hashEntry image base outBlob) hashTrace out
  result : ShaCallResult (address image base .hash) (hashEntry image base outBlob) out
    (message c.blob c.commitment) hashTrace
  digest : Crypto.Kzg.FrFromDigest.digestAt out.mem ((scratchData c.cpu) + 131200#64) =
    (Crypto.Reference.sha256 (message c.blob c.commitment)).2

private theorem hash_tail_effect (s : State) : runDecoded Fragment.blobTail.instructions s =
    argumentState (committed s) .x22 := by
  change runDecoded (copyCommitment ++ callArguments .x22) s = _
  rw [Crypto.Poly1305.ARM64.run_append]
  exact argument_effect (committed s) .x22 (.inl rfl)

private theorem hash_tail_fetch {image : Image} {base : Word} (s : State)
    (pc : s.pc = base + 140#64)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem)
    (live : (committed s).status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (argumentState (committed s) .x22) ∧
      events.length = 9 ∧
      events = decodedEvents Fragment.blobTail.instructions s := by
  have after : (argumentState (committed s) .x22).status = .Running := live
  have running := (congrArg State.status (hash_tail_effect s)).trans after
  let obs := decodedEvents Fragment.blobTail.instructions s
  have observed := fragment_observed image base .blobTail s pc loaded running
  rw [hash_tail_effect] at observed
  have count : obs.length = 9 := by
    change (decodedEvents Fragment.blobTail.instructions s).length = 9
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  exact ⟨obs, observed, count, rfl⟩

private theorem hash_tail_call {image : Image} {base : Word} (s : State)
    (pc : s.pc = base + 140#64)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem)
    (afterCopy : (committed s).pc = s.pc + 24#64)
    (live : (committed s).status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (hashEntry image base s) ∧ events.length = 10 ∧
      events = beforeHash image s := by
  obtain ⟨events, tail, length, observed⟩ := hash_tail_fetch s pc loaded live
  let arg := argumentState (committed s) .x22
  have branchPC : arg.pc = base + 176#64 := by
    change (committed s).pc + 12#64 = _
    rw [afterCopy, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have branch := call_fetched image base .hash arg branchPC (tail.keeps_code loaded) live
  refine ⟨_, tail.append branch, ?_, ?_⟩
  · rw [List.length_append, length, List.length_singleton]
  · rw [observed]; rfl

private theorem hash_tail_platform (image : Image) (base : Word) (s : State) :
    RegisterFrame keepPlatformRegister s (hashEntry image base s) := by
  have tail := wrapper_fragment_platform .blobTail s
  rw [hash_tail_effect] at tail
  exact tail.trans (call_platform image base .hash (argumentState (committed s) .x22))

theorem prepare_hash_path {image : Image} {base : Word} (c : Invocation image base)
    (outBlob : State) (progress : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (platform : RegisterFrame keepPlatformRegister c.cpu outBlob)
    (copied : ∃ events, LinkedExecution (text image base) c.cpu events outBlob ∧ events.length = 32799 ∧ events = beforeBlob c.cpu) :
    ∃ wrapper, LinkedExecution (text image base) c.cpu wrapper (hashEntry image base outBlob) ∧
        wrapper.length = 32809 ∧ wrapper = beforeBlob c.cpu ++ beforeHash image outBlob ∧ RegisterFrame keepPlatformRegister c.cpu (hashEntry image base outBlob) := by
  obtain ⟨start, wasCopied, steps, startTrace⟩ := copied
  have itsCode := wasCopied.keeps_code (c.load .wrapper)
  have post := commitment_post c outBlob progress
  have live := post.2.2.2.1.trans (progress.live.trans c.running)
  have atTail : outBlob.pc = base + 140#64 := by
    rw [progress.pc, if_pos rfl, blob_start_pc, c.pc, BitVec.add_assoc]
    rfl
  obtain ⟨tail, ranTail, tailLen, tailTrace⟩ := hash_tail_call outBlob atTail itsCode post.1 live
  refine ⟨_, wasCopied.append ranTail, ?_, ?_, platform.trans (hash_tail_platform image base outBlob)⟩
  · rw [List.length_append, steps, tailLen]
  · rw [startTrace, tailTrace]

private theorem execute_hash_stage {image : Image} {base : Word} (c : Invocation image base)
    (outBlob : State) (progress : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    {events : List InstructionObservation}
    (initialized : LinkedExecution (text image base) c.cpu events (hashEntry image base outBlob)) :
    ∃ out hashTrace,
      LinkedExecution (text image base) (hashEntry image base outBlob) hashTrace out ∧
      ShaCallResult (address image base .hash) (hashEntry image base outBlob) out
        (message c.blob c.commitment) hashTrace ∧
      Crypto.Kzg.FrFromDigest.digestAt out.mem ((scratchData c.cpu) + 131200#64) =
        (Crypto.Reference.sha256 (message c.blob c.commitment)).2 := by
  have le := initialized.keeps_code (c.load .hash)
  have resources := hash_entry_ready c outBlob progress le
  have live := (hash_entry_regs c outBlob progress).2.2.2.2.2.2
  obtain ⟨out, body, verified, result, digest⟩ :=
    execute_hash image base (hashEntry image base outBlob) c.blob c.commitment rfl live resources.1 resources.2
  rw [(hash_entry_regs c outBlob progress).2.1] at digest
  exact ⟨out, body, verified, result, digest⟩

theorem complete_hash_path {image : Image} {base : Word} (c : Invocation image base)
    (outBlob : State) (progress : BlobCopyPrefix (blobStart c.cpu) outBlob 8192 8192)
    (platform : RegisterFrame keepPlatformRegister c.cpu outBlob)
    (copied : ∃ events, LinkedExecution (text image base) c.cpu events outBlob ∧ events.length = 32799 ∧ events = beforeBlob c.cpu) :
    ∃ out wrapper hashTrace, HashPath c outBlob out wrapper hashTrace := by
  obtain ⟨head, initial, length, trace, regs⟩ := prepare_hash_path c outBlob progress platform copied
  obtain ⟨out, hash, ran, result, digest⟩ := execute_hash_stage c outBlob progress initial
  exact ⟨out, head, hash, progress, initial, length, trace, regs, ran, result, digest⟩

theorem wrapper_runs_hash {image : Image} {base : Word} (c : Invocation image base) :
    ∃ outBlob out wrapper hashTrace, HashPath c outBlob out wrapper hashTrace := by
  have startLive : (blobStart c.cpu).status = .Running := c.running
  let enter := startEvents c.cpu
  have entryLen : enter.length = 31 := by
    simp only [enter, startEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  have beginRun := fragment_observed image base .enter c.cpu
    (by simpa [Fragment.offset] using c.pc) (c.load .wrapper)
    ((congrArg State.status (frame_effect c)).trans c.running)
  have p := wrapper_fragment_platform .enter c.cpu
  change LinkedExecution _ _ _ (runDecoded (saveCode 96#64) c.cpu) at beginRun
  change RegisterFrame _ _ (runDecoded (saveCode 96#64) c.cpu) at p
  rw [frame_effect c] at beginRun p
  have guardRun := fragment_observed image base .capacity (framed c.cpu)
    (by change c.cpu.pc + 28#64 = base + 28#64; rw [c.pc])
    (beginRun.keeps_code (c.load .wrapper)) ((congrArg State.status (guard_effect c)).trans c.running)
  have q := wrapper_fragment_platform .capacity (framed c.cpu)
  change LinkedExecution _ _ _ (runDecoded Qualified.checkOps (framed c.cpu)) at guardRun
  change RegisterFrame _ _ (runDecoded Qualified.checkOps (framed c.cpu)) at q
  rw [guard_effect c] at guardRun q
  have checked := beginRun.append guardRun
  have body := fragment_observed image base .entry (accepted c.cpu)
    (by change c.cpu.pc + 28#64 + 20#64 = base + 48#64; rw [c.pc, BitVec.add_assoc]; rfl)
    (checked.keeps_code (c.load .wrapper)) ((congrArg State.status (entry_effect c)).trans startLive)
  have z := wrapper_fragment_platform .entry (accepted c.cpu)
  change LinkedExecution _ _ _ (runDecoded header (accepted c.cpu)) at body
  change RegisterFrame _ _ (runDecoded header (accepted c.cpu)) at z
  rw [entry_effect c] at body z
  have entry : LinkedExecution (text image base) c.cpu enter (blobStart c.cpu) := checked.append body
  have atLoop : (blobStart c.cpu).pc = base + 124#64 := by rw [blob_start_pc, c.pc]
  obtain ⟨copies, ranCopies, copyLen, copyTrace⟩ := copy_loop_fetched image base (blobStart c.cpu) 8192 8192
    (by decide) (by decide) (by decide) (blob_start_regs c.cpu).2.2.1 (blob_start_grants c)
    atLoop (entry.keeps_code (c.load .wrapper)) startLive
  have goes : LinkedExecution (text image base) (blobStart c.cpu) copies (blobEnd c.cpu) :=
    replay_linked (routine := Routine.wrapper) ranCopies (allowed_copy_instructions 8192)
  have steps : (enter ++ copies).length = 32799 := by
    rw [List.length_append, entryLen, copyLen]
  have keep : RegisterFrame keepPlatformRegister c.cpu (blobEnd c.cpu) :=
    ((p.trans q).trans z).trans (copy_platform (blobStart c.cpu) 8192)
  obtain ⟨out, wrapper, hashTrace, h⟩ := complete_hash_path c (blobEnd c.cpu) (blob_end_point c) keep
    ⟨enter ++ copies, entry.append goes, steps, by rw [copyTrace]; rfl⟩
  exact ⟨_, out, wrapper, hashTrace, h⟩

end Crypto.Kzg.Challenge.ARM64
