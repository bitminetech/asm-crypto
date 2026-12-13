import Proofs.Ed25519Verify.ARM64Frame
import Proofs.Ed25519Sign.ARM64Dispatch

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt fragment_replay Replay localInstruction)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch_effect)

abbrev rootImage (base : BitVec 64) (_ : Unit) := program base

private def mov (dest source : Reg) : Instr := .logicalShift .W64 .ORR dest .xzr source .LSL 0
def decoderSetup : List Instr :=
  [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3, mov .x0 .x19,
    .addSubImm .W64 .ADD .x1 .sp 0 false]
def decoderBranch : Instr := .bl 0xda8#64
def decoderReady (s : State) := runDecoded decoderSetup s
def decoderEntry (s : State) := runDecoded [decoderBranch] (decoderReady s)

set_option maxRecDepth 16000 in
theorem decoder_dispatch_decodes :
    checkStraightLine program 32 decoderSetup = true ∧ decodeAt program 56 = some decoderBranch := by
  decide +kernel

theorem decoder_setup (s : State) :
    (decoderReady s).pc = s.pc + 24#64 ∧ (decoderReady s).mem = s.mem ∧
    (decoderReady s).sp = s.sp ∧ (decoderReady s).status = s.status ∧
    (decoderReady s).readReg64 .x0 = s.readReg64 .x0 ∧ (decoderReady s).readReg64 .x1 = s.sp ∧
    (decoderReady s).readReg64 .x19 = s.readReg64 .x0 ∧
    (decoderReady s).readReg64 .x20 = s.readReg64 .x1 ∧
    (decoderReady s).readReg64 .x21 = s.readReg64 .x2 ∧
    (decoderReady s).readReg64 .x22 = s.readReg64 .x3 := by
  simp (config := {decide := true}) [decoderReady, decoderSetup, mov, runDecoded,
    execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execAddSubImm, evalAddSub, addWithCarry64_add,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem decoder_entry (base : BitVec 64) (s : State) (pc : s.pc = base + 32#64) :
    (decoderEntry s).pc = base + 0xde0#64 ∧
    (decoderEntry s).readReg64 .lr = base + 60#64 ∧
    (decoderEntry s).mem = s.mem ∧ (decoderEntry s).sp = s.sp := by
  have setup := decoder_setup s
  have branch := linkedBranch_effect (decoderReady s) 0xda8#64
  change (decoderEntry s).pc = _ ∧ (decoderEntry s).readReg64 .lr = _ ∧
    (decoderEntry s).mem = _ ∧ (decoderEntry s).sp = _
  exact ⟨by rw [show (decoderEntry s).pc = _ from branch.target, setup.1, pc, BitVec.add_assoc,
      BitVec.add_assoc]; rfl, by rw [show (decoderEntry s).readReg64 .lr = _ from branch.link,
      setup.1, pc, BitVec.add_assoc, BitVec.add_assoc]; rfl,
    branch.memory.trans setup.2.1, (show (decoderEntry s).sp = (decoderReady s).sp from rfl).trans setup.2.2.1⟩

private theorem attachSetup {base : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation} (path : Replay (program base) s code events out)
    (chain : code.all localInstruction = true) :
    LinkedExecution (rootImage base) s events out := by
  induction path with
  | nil state live => exact .nil state live
  | step live declared fetched _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at chain
    exact .step (routine := ()) (.localStep chain.1) live declared fetched (ih chain.2)

set_option maxRecDepth 16000 in
theorem decoder_dispatch_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 32#64) (live : s.status = .Running)
    (text : (program base).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (rootImage base) s events (decoderEntry s) ∧ events.length = 7 := by
  have setup := decoder_setup s
  have readyLive := setup.2.2.2.1.trans live
  obtain ⟨events, replay⟩ := fragment_replay decoder_dispatch_decodes.1 pc text readyLive
  have front := attachSetup replay (by decide +kernel)
  have atCall : (decoderReady s).pc = base + 56#64 := by
    rw [setup.1, pc, BitVec.add_assoc]
    rfl
  have offset : ((decoderReady s).pc - base).toNat = 56 := by
    rw [atCall, address_delta]
    rfl
  have declared : (program base).fetch (decoderReady s).pc = some decoderBranch := by
    change ((program base).readWordOff ((decoderReady s).pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact decoder_dispatch_decodes.2
  have readyText : (program base).CodeLoaded (decoderReady s).mem := setup.2.1.symm ▸ text
  have branch := linkedBranch_effect (decoderReady s) 0xda8#64
  have back : LinkedExecution (rootImage base) (decoderReady s)
      [instructionObservation decoderBranch (decoderReady s)] (decoderEntry s) :=
    .step (routine := ()) (.call _) readyLive declared (loaded_fetch_of_fetch readyText declared)
      (.nil _ (branch.status.trans readyLive))
  exact ⟨_, front.append back, by simp [replay.event_count, decoderSetup]⟩

end Crypto.Ed25519.Verify.ARM64
