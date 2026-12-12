import Proofs.Ed25519Hash.ARM64Wrapper
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation loaded_fetch_of_fetch runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.Poly1305.ARM64 (decodeAt fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

inductive HashCall where
  | init | prefix | message | final

def HashCall.offset : HashCall → Nat
  | .init => 68
  | .prefix => 80
  | .message => 92
  | .final => 104

def HashCall.childOffset : HashCall → BitVec 64
  | .init => 112
  | .prefix | .message => 160
  | .final => 464

def HashCall.arguments : HashCall → List Instr
  | .init => initArgs
  | .prefix => prefixArgs
  | .message => messageArgs
  | .final => finalArgs

def HashCall.argumentOffset : HashCall → Nat
  | .init => 64
  | .prefix => 72
  | .message => 84
  | .final => 96

def HashCall.secondArgument (site : HashCall) (s : State) : BitVec 64 :=
  match site with
  | .init => s.readReg64 .x1
  | .prefix => s.sp + 208#64
  | .message => s.readReg64 .x20
  | .final => s.readReg64 .x19

def HashCall.displacement (site : HashCall) (profile : LinkProfile) :=
  shaBaseOffset profile + site.childOffset - BitVec.ofNat 64 site.offset

def HashCall.instruction (site : HashCall) (profile : LinkProfile) :=
  Instr.bl (site.displacement profile)

theorem HashCall.decoded (site : HashCall) (profile : LinkProfile) :
    decodeAt (linkedProgram profile) site.offset = some (site.instruction profile) := by
  have sites := call_sites profile
  cases site
  · exact sites.1
  · exact sites.2.1
  · exact sites.2.2.1
  · exact sites.2.2.2

theorem HashCall.arguments_decoded (site : HashCall) (profile : LinkProfile) :
    Crypto.Poly1305.ARM64.checkStraightLine (linkedProgram profile) site.argumentOffset site.arguments = true := by
  have parts := (wrapper_decodes profile).2.2.2
  cases site
  · exact parts.1
  · exact parts.2.1
  · exact parts.2.2.1
  · exact parts.2.2.2.1

set_option maxRecDepth 10000 in
theorem HashCall.arguments_effect (site : HashCall) (s : State) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset) :
    let out := runDecoded site.arguments s
    out.pc = base + BitVec.ofNat 64 site.offset ∧ out.sp = s.sp ∧
    out.status = s.status ∧ out.mem = s.mem ∧
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = site.secondArgument s := by
  cases site <;>
  simp (config := {decide := true}) [HashCall.argumentOffset, HashCall.arguments, HashCall.offset,
    HashCall.secondArgument, initArgs, prefixArgs, messageArgs, finalArgs, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64,
    addWithCarry64_add, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, pc, BitVec.add_assoc]

theorem HashCall.branch_effect (site : HashCall) (profile : LinkProfile) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    let out := runDecoded [site.instruction profile] s
    out.pc = base + shaBaseOffset profile + site.childOffset ∧ out.sp = s.sp ∧
    out.status = s.status ∧ out.mem = s.mem ∧ out.readReg64 .lr = s.pc + 4#64 ∧
    out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 := by
  constructor
  · change s.pc + site.displacement profile = _
    rw [pc]
    unfold HashCall.displacement
    bv_omega
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HashCall.linked (site : HashCall) (profile : LinkProfile) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedReplay s [instructionObservation (site.instruction profile) s]
      (runDecoded [site.instruction profile] s) := by
  have delta : (s.pc - base).toNat = site.offset := by
    rw [pc, Crypto.ARM64.Imported.address_delta]
    cases site <;> decide +kernel
  have declared : (linkedProgram profile base).fetch s.pc = some (site.instruction profile) := by
    change (((linkedProgram profile base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [delta]
    exact site.decoded profile
  exact .step rfl live declared (loaded_fetch_of_fetch loaded declared) (.nil _ live)

theorem HashCall.matched (site : HashCall) (profile : LinkProfile) (base : BitVec 64) (s t : State)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (loadedS : (linkedProgram profile base).CodeLoaded s.mem)
    (loadedT : (linkedProgram profile base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ event, LinkedReplay s [event] (runDecoded [site.instruction profile] s) ∧
      LinkedReplay t [event] (runDecoded [site.instruction profile] t) := by
  have same : instructionObservation (site.instruction profile) s =
      instructionObservation (site.instruction profile) t := by
    change (⟨s.pc, s.pc + _, s.sp, s.sp, []⟩ : InstructionObservation) =
      ⟨t.pc, t.pc + _, t.sp, t.sp, []⟩
    rw [pcS, pcT, sp]
  exact ⟨_, site.linked profile base s pcS loadedS liveS,
    same.symm ▸ site.linked profile base t pcT loadedT liveT⟩

def HashCall.enter (site : HashCall) (profile : LinkProfile) (s : State) :=
  runDecoded [site.instruction profile] (runDecoded site.arguments s)

theorem HashCall.arguments_linked (site : HashCall) (profile : LinkProfile) (base : BitVec 64)
    (s : State) (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedReplay s (decodedEvents site.arguments s) (runDecoded site.arguments s) := by
  have effect := site.arguments_effect s base pc
  obtain ⟨events, run⟩ := fragment_replay (site.arguments_decoded profile) pc loaded
    (effect.2.2.1.trans live)
  have permitted : site.arguments.all Crypto.Ed25519.PublicKey.ARM64.linkedInstruction = true := by
    cases site <;> decide +kernel
  exact run.decoded_events ▸ LinkedReplay.from run permitted

theorem HashCall.arguments_events (site : HashCall) (s t : State) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) : decodedEvents site.arguments s = decodedEvents site.arguments t := by
  cases site <;> simp [HashCall.arguments, initArgs, prefixArgs, messageArgs, finalArgs, decodedEvents,
    instructionObservation, Crypto.ARM64.Imported.dataAccesses, execInstWithSvc, execAddSubImm,
    evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, addWithCarry64_add, State.readReg,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, pc, sp]

theorem HashCall.handoff (site : HashCall) (profile : LinkProfile) (base : BitVec 64)
    (s : State) (pc : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedReplay s events (site.enter profile s) ∧
      (site.enter profile s).pc = base + shaBaseOffset profile + site.childOffset ∧
      (site.enter profile s).sp = s.sp ∧ (site.enter profile s).mem = s.mem ∧
      (site.enter profile s).status = .Running ∧
      (site.enter profile s).readReg64 .lr = base + BitVec.ofNat 64 site.offset + 4#64 ∧
      (site.enter profile s).readReg64 .x0 = s.sp ∧
      (site.enter profile s).readReg64 .x1 = site.secondArgument s ∧
      events.length = site.arguments.length + 1 := by
  let args := runDecoded site.arguments s
  have effect := site.arguments_effect s base pc
  have branch := site.branch_effect profile base args effect.1
  have setup := site.arguments_linked profile base s pc loaded live
  have call := site.linked profile base args effect.1 (setup.keepsCode loaded) (effect.2.2.1.trans live)
  exact ⟨_, setup.append call, branch.1, branch.2.1.trans effect.2.1,
    branch.2.2.2.1.trans effect.2.2.2.1, branch.2.2.1.trans (effect.2.2.1.trans live),
    branch.2.2.2.2.1.trans (congrArg (· + 4#64) effect.1),
    branch.2.2.2.2.2.1.trans effect.2.2.2.2.1,
    branch.2.2.2.2.2.2.trans effect.2.2.2.2.2, by simp⟩

theorem HashCall.handoff_matched (site : HashCall) (profile : LinkProfile) (base : BitVec 64)
    (s t : State) (pcS : s.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.argumentOffset)
    (loadedS : (linkedProgram profile base).CodeLoaded s.mem)
    (loadedT : (linkedProgram profile base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (site.enter profile s) ∧
      LinkedReplay t events (site.enter profile t) ∧ events.length = site.arguments.length + 1 := by
  have a := site.arguments_effect s base pcS
  have b := site.arguments_effect t base pcT
  have runA := site.arguments_linked profile base s pcS loadedS liveS
  have runB := site.arguments_linked profile base t pcT loadedT liveT
  obtain ⟨event, edgeA, edgeB⟩ := site.matched profile base _ _ a.1 b.1
    (runA.keepsCode loadedS) (runB.keepsCode loadedT) (a.2.2.1.trans liveS) (b.2.2.1.trans liveT)
    (a.2.1.trans (sp.trans b.2.1.symm))
  have same := site.arguments_events s t (pcS.trans pcT.symm) sp
  exact ⟨_, runA.append edgeA, (same.symm ▸ runB).append edgeB, by simp⟩

end Crypto.Ed25519.Hash.ARM64
