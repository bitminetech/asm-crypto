import Proofs.SHA512Block.ARM64SeedFinalReference

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)

def seedWrapperProgram := SeedRoutine.wrapper.image

inductive WrapperCall
  | init | update | finalize

def WrapperCall.offset : WrapperCall → Nat
  | .init => 44
  | .update => 56
  | .finalize => 68

def WrapperCall.target : WrapperCall → Nat
  | .init => 112
  | .update => 160
  | .finalize => 384

def WrapperCall.branch (call : WrapperCall) : Arm64.Instr :=
  .bl (BitVec.ofNat 64 (call.target - call.offset))

def wrapperInitArgs : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
    .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
    .addSubImm .W64 .ADD .x0 .sp 0#12 false]

def wrapperUpdateArgs : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
    .logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0]

def wrapperFinalArgs : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false,
    .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0]

theorem wrapperArgs_decodes :
    checkStraightLine seedWrapperProgram 32 wrapperInitArgs = true ∧
    checkStraightLine seedWrapperProgram 48 wrapperUpdateArgs = true ∧
    checkStraightLine seedWrapperProgram 60 wrapperFinalArgs = true ∧
    checkStraightLine seedWrapperProgram 72 seedStatusZero = true := by decide +kernel

private theorem wrapperCall_decodes (call : WrapperCall) :
    decodeAt seedWrapperProgram call.offset = some call.branch := by cases call <;> decide +kernel

def wrapperCallee (call : WrapperCall) (s : Arm64.State) := runDecoded [call.branch] s

structure WrapperCallView (call : WrapperCall) (base : Word) (s out : Arm64.State) : Prop where
  entry : out.pc = base + BitVec.ofNat 64 call.target
  link : out.readReg64 .lr = base + BitVec.ofNat 64 (call.offset + 4)
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  status : out.status = s.status

private theorem wrapperCall_effect (call : WrapperCall) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 call.offset) :
    WrapperCallView call base s (wrapperCallee call s) := by
  cases call <;> constructor <;>
    simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, WrapperCall.offset,
      WrapperCall.target, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, pc, WrapperCall.offset, BitVec.add_assoc]

theorem wrapperCall_replays (call : WrapperCall) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 call.offset)
    (code : (seedWrapperProgram base).CodeLoaded s.mem) (status : s.status = .Running) :
    Replay (seedWrapperProgram base) s [call.branch] [instructionObservation call.branch s] (wrapperCallee call s) ∧
      WrapperCallView call base s (wrapperCallee call s) := by
  have small (c : WrapperCall) : c.offset < 2^64 := by cases c <;> decide
  have offset : (s.pc - base).toNat = call.offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small call)]
  have decoded : (seedWrapperProgram base).fetch s.pc = some call.branch := by
    change ((seedWrapperProgram base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact wrapperCall_decodes call
  have result := wrapperCall_effect call base s pc
  exact ⟨.step status decoded (loaded_fetch_of_fetch code decoded) (.nil _ (result.status.trans status)), result⟩

end Crypto.SHA512Block.ARM64
