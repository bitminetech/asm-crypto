import Proofs.SHA512Blocks.ARM64SeedDigest
import Proofs.SHA512Blocks.ARM64FinalTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Reference.SHA512Block (Word initial hashSeed compress seedBlock)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.SHA512Block.ARM64

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.final

def preparedSeed (s : Arm64.State) := finalPadLength (finalStarted s)
def emittedSeed (s : Arm64.State) := emitDigest (digestStart (preparedSeed s)) 8
def returnedSeed (s : Arm64.State) := finalReturned (emittedSeed s)

structure FixedFinalPlacement (base : Word) (s : Arm64.State) : Prop where
  ownFrame : SeedFrameGrants s
  pad : SeedPadPlacement (finalStarted s)
  compression : Subcall (shortEntry (preparedSeed s)) 1#64
  digestCode : (final base).CodeLoaded (shortReturned (preparedSeed s)).mem
  digest : DigestOutputGrant (digestStart (preparedSeed s))
  returnFrame : SeedFrameReturn .finalize s (finalReturning (emittedSeed s))

structure FixedFinalPath (base : Word) (s : Arm64.State) : Prop where
  prepare : FinalReplay bytes base s (preparedSeed s)
  call : ∃ events, Replay (final base) (preparedSeed s) (shortArgs ++ [shortBranch]) events
    (shortEntry (preparedSeed s))
  compression : ∃ ops events, Replay (blockProgram (shortEntry (preparedSeed s)).pc)
    (shortEntry (preparedSeed s)) ops events (shortReturned (preparedSeed s)) ∧ ops.all localInstruction = true
  digestAndReturn : FinalReplay bytes base (shortReturned (preparedSeed s)) (returnedSeed s)
  restores : SeedFrameRestored s (finalReturning (emittedSeed s)) (returnedSeed s)

private theorem emission_ends (s : Arm64.State) (base : Word)
    (grant : DigestOutputGrant s) (pc : s.pc = base + 172#64) :
    (emitDigest s 8).pc = base + 196#64 := by
  have d := emitDigest_effect s grant 8 (by decide)
  rw [d.pc, if_pos rfl, pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem fixedFinal_replays {base : Word} (s : Arm64.State)
    (atEntry : s.pc = base) (live : s.status = .Running)
    (loaded : (final base).CodeLoaded s.mem)
    (inv : FixedFinalPlacement base s) : FixedFinalPath base s := by
  obtain ⟨start, pc, awake⟩ := start_replays base s inv.ownFrame atEntry loaded live
  obtain ⟨padding, paddedPC⟩ := padded_replays base (finalStarted s) inv.pad pc (start.keepCode loaded) awake
  have allBefore := start.trans padding
  have paddedLive : (preparedSeed s).status = .Running := by
    obtain ⟨_, _, ran, _⟩ := padding
    exact ran.done_running
  obtain ⟨_, args, call⟩ := shortEntry_replay paddedPC paddedLive (allBefore.keepCode loaded)
  obtain ⟨ops, trace, run, _, localForms, _⟩ :=
    inv.compression.publicTrace inv.compression (by
      exact ⟨by constructor <;> rfl, rfl, rfl⟩)
  have digest := shortDigest_replays (preparedSeed s) paddedPC paddedLive inv.compression inv.digestCode inv.digest
  have position := digestStart_pc (preparedSeed s) paddedPC inv.compression
  obtain ⟨tail, restore⟩ := return_replays base s _ inv.returnFrame
    (emission_ends _ _ inv.digest position) (digest.keepCode inv.digestCode) live
  exact ⟨allBefore, ⟨_, args.append call⟩, ⟨ops, trace, run, localForms⟩, digest.trans tail, restore⟩

private theorem status_memory (s : Arm64.State) : (finalReturning s).mem = s.mem := rfl

private theorem hashSeed_byte_eq (seed : Vector UInt8 32) (state : Crypto.Reference.SHA512Block.State)
    (iv : state = initial) (i : Fin 64) :
    (compress (seedBlock seed) state).bytes[i.val].toBitVec = (hashSeed seed)[i.val].toBitVec := by
  subst state
  rfl

attribute [local irreducible] runDecoded emitDigest returned

set_option maxRecDepth 8192 in
theorem fixedFinal_reference {base : Word} (s : Arm64.State) (seed : Vector UInt8 32)
    (inv : FixedFinalPlacement base s) (entry : s.pc = base) (live : s.status = .Running)
    (text : (final base).CodeLoaded s.mem)
    (copied : ∀ i : Fin 32, (finalStarted s).mem.read8
      ((finalStarted s).readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (iv : inputHash (shortEntry (preparedSeed s)) = initial)
    (i : Fin 64) :
    (returnedSeed s).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  obtain ⟨opening, pc, running⟩ := start_replays base s inv.ownFrame entry text live
  have padSite := (padded_replays base (finalStarted s) inv.pad pc (opening.keepCode text) running).2
  have words := fixedSeedDigest_reference (finalStarted s) seed inv.pad padSite copied inv.compression inv.digest i
  have output := (finalStart_effect s inv.ownFrame).2.1
  have restore := (fixedFinal_replays s entry live text inv).restores
  have mem : (returnedSeed s).mem = (emittedSeed s).mem :=
    restore.memory.trans (status_memory _)
  have read := (congrArg (fun (m : Arm64.Memory) => m.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val)) mem).trans
    (congrArg (fun (p : Word) => (emittedSeed s).mem.read8 (p + BitVec.ofNat 64 i.val)) output.symm)
  exact read.trans (words.trans (hashSeed_byte_eq seed _ iv i))

end Crypto.SHA512Blocks.ARM64.Caller
