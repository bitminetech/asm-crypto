import Proofs.Ed25519Hash.ARM64Wrapper
import Proofs.Ed25519PublicKey.ARM64LinkedCore

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation loaded_fetch_of_fetch runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.Poly1305.ARM64 (decodeAt)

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

end Crypto.Ed25519.Hash.ARM64
