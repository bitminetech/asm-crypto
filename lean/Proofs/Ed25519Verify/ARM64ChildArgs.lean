import Proofs.Ed25519Verify.ARM64MultiplyAdmission

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open private decodedPlatform dispatchPlatformInstruction from Proofs.Ed25519Sign.ARM64SavedArgs
open private mov addi from Proofs.Ed25519Verify.ARM64Dispatch

def childArgs (stage : Stage) (base : BitVec 64) (s : State) : BitVec 64 × BitVec 64 × BitVec 64 :=
  match stage with
  | .decode => (s.readReg64 .x0, s.sp, s.readReg64 .x2)
  | .hash => (s.sp + 448#64, base + 0x2c8#64, s.readReg64 .x20)
  | .reduce => (s.sp + 384#64, s.sp + 448#64, s.readReg64 .x2)
  | .baseMul => (s.readReg64 .x21 + 32#64, base + 0x1670#64, s.sp + 128#64)
  | .keyMul => (s.sp + 448#64, s.sp, s.sp + 256#64)
  | .negateX => (s.sp + 576#64, s.sp + 256#64, s.sp)
  | .negateT => (s.sp + 576#64, s.sp + 352#64, s.sp)
  | .add => (s.sp + 128#64, s.sp + 256#64, s.sp + 384#64)
  | .encode => (s.sp + 384#64, s.sp, s.readReg64 .x2)

structure ChildArgs (stage : Stage) (base : BitVec 64) (s entry : State) : Prop where
  pc : entry.pc = base + BitVec.ofNat 64 (stageTarget stage)
  link : entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite stage + 4)
  sp : entry.sp = s.sp
  live : entry.status = s.status
  regs : (entry.readReg64 .x0, entry.readReg64 .x1, entry.readReg64 .x2) = childArgs stage base s
  digest : stage = .hash → entry.readReg64 .x3 = s.sp + 384#64
  preserved : stage ≠ .decode → entry.readReg64 .x19 = s.readReg64 .x19 ∧ entry.readReg64 .x20 = s.readReg64 .x20 ∧
    entry.readReg64 .x21 = s.readReg64 .x21 ∧ entry.readReg64 .x22 = s.readReg64 .x22
  platform : NativeABIFields s entry

set_option maxRecDepth 20000 in
private theorem setupPlatformCheck (stage : Stage) :
    (stageSetup stage).all dispatchPlatformInstruction = true := by cases stage <;> decide +kernel

private theorem branchPlatformCheck (delta : BitVec 64) :
    ([Instr.bl delta]).all dispatchPlatformInstruction = true := rfl

private theorem platformStage (stage : Stage) (s : State) : NativeABIFields s (childEntry stage s) :=
  Crypto.Ed25519.PointEncode.ARM64.platformCompose
    (decodedPlatform (stageSetup stage) s (setupPlatformCheck stage))
    (decodedPlatform [.bl (callDelta stage)] (runDecoded (stageSetup stage) s) (branchPlatformCheck _))

private theorem stagePC {stage : Stage} {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage)) :
    (runDecoded (stageSetup stage) s).pc = base + BitVec.ofNat 64 (stageSite stage) := by
  rw [(stage_arguments stage s).2.2.2, pc, stageSite, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem childArgs_exact (stage : Stage) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage)) :
    ChildArgs stage base s (childEntry stage s) := by
  let t := runDecoded (stageSetup stage) s
  have branch := Crypto.Ed25519.PublicKey.ARM64.linkedBranch_effect t (callDelta stage)
  have atSite : t.pc = base + BitVec.ofNat 64 (stageSite stage) := stagePC pc
  have setup := stage_arguments stage s
  refine ⟨?_, ?_, setup.2.1, branch.status.trans setup.1, ?_, ?_, ?_, platformStage stage s⟩
  · rw [show (childEntry stage s).pc = _ from branch.target, atSite, callDelta]
    bv_omega
  · rw [show (childEntry stage s).readReg64 .lr = _ from branch.link, atSite, BitVec.ofNat_add, BitVec.add_assoc]
  · have skip (r : Reg) (ne : r ≠ .lr) : (childEntry stage s).readReg64 r = t.readReg64 r := by
      cases r
      case sp => rfl
      case xzr => rfl
      case gpr r =>
        have away : r ≠ 30#5 := fun eq => ne (by rw [eq])
        change ((t.writeReg64 .lr (t.pc + 4#64)).setPC (t.pc + callDelta stage)).readReg64 (.gpr r) =
          t.readReg64 (.gpr r)
        simp [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, away]
    rw [skip .x0 (by decide), skip .x1 (by decide), skip .x2 (by decide)]
    cases stage
    case decode =>
      obtain ⟨_, _, _, _, a, b, _⟩ := decoder_setup s
      change ((decoderReady s).readReg64 .x0, (decoderReady s).readReg64 .x1,
        (decoderReady s).readReg64 .x2) = (s.readReg64 .x0, s.sp, s.readReg64 .x2)
      rw [a, b]
      rfl
    all_goals
      simp (config := {decide := true}) [t, stageSetup, stageStart, childArgs, mov, addi, runDecoded,
        execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execAddSubImm, evalAddSub,
        addWithCarry64_add, State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC,
        RegFile.read, RegFile.write, BitVec.add_assoc, pc]
  · rintro rfl
    simp (config := {decide := true}) [childEntry, linkedBranch, stageSetup, mov, addi, runDecoded,
        execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execAddSubImm, evalAddSub,
        addWithCarry64_add, State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC,
        State.setPC, RegFile.read, RegFile.write]
  · intro ne
    cases stage
    case decode => exact (ne rfl).elim
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩

attribute [local irreducible] childEntry in
theorem childArgs_transfer (stage : Stage) {base : BitVec 64} {s entry : State}
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart stage))
    (cpu : CPUProjection entry = CPUProjection (childEntry stage s)) :
    ChildArgs stage base s entry := by
  have facts := childArgs_exact stage base s pc
  have reg (r : Reg) : entry.readReg64 r = (childEntry stage s).readReg64 r :=
    (projection_read64 entry r).symm.trans
      ((congrArg (fun st : State => st.readReg64 r) cpu).trans (projection_read64 (childEntry stage s) r))
  refine ⟨?_, (reg _).trans facts.link, ?_, ?_, ?_, ?_, ?_,
    Crypto.Ed25519.PointEncode.ARM64.platformCompose facts.platform
      (Crypto.Ed25519.Sign.ARM64.Expander.platformFromProjection cpu)⟩
  · have proj : (CPUProjection entry).pc = (CPUProjection (childEntry stage s)).pc := congrArg State.pc cpu
    simpa only [projection_pc] using proj.trans facts.pc
  · have proj : (CPUProjection entry).sp = (CPUProjection (childEntry stage s)).sp := congrArg State.sp cpu
    simpa only [projection_sp] using proj.trans facts.sp
  · have proj : (CPUProjection entry).status = (CPUProjection (childEntry stage s)).status := congrArg State.status cpu
    simpa only [projection_status] using proj.trans facts.live
  · rw [reg .x0, reg .x1, reg .x2, facts.regs]
  · intro eq
    exact (reg _).trans (facts.digest eq)
  · intro ne
    obtain ⟨a, b, c, d⟩ := facts.preserved ne
    exact ⟨(reg _).trans a, (reg _).trans b, (reg _).trans c, (reg _).trans d⟩

end Crypto.Ed25519.Verify.ARM64
