import Proofs.Secp256k1Verify.ARMLiftCode

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)

def pointed (s : State) := runDecoded pointers (framed s)

structure Pointed (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 60#64
  stack : t.sp = s.sp - 928#64
  input : t.readReg64 .x0 = s.readReg64 .x0
  dest : t.readReg64 .x1 = s.sp - 928#64
  key : t.readReg64 .x19 = s.readReg64 .x0
  digest : t.readReg64 .x20 = s.readReg64 .x1
  signature : t.readReg64 .x21 = s.readReg64 .x2
  output : t.readReg64 .x22 = s.readReg64 .x3
  order : t.readReg64 .x26 = base + 4792#64
  memory : t.mem = (framed s).mem
  platform : t.readReg64 .x18 = s.readReg64 .x18
  live : t.status = .Running

private theorem pointer_effect (s : State) :
    let t := runDecoded pointers s
    t.pc = s.pc + 28#64 ∧
    t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x0 ∧
    t.readReg64 .x20 = s.readReg64 .x1 ∧
    t.readReg64 .x21 = s.readReg64 .x2 ∧
    t.readReg64 .x22 = s.readReg64 .x3 ∧
    t.readReg64 .x26 = s.pc + 4760#64 ∧
    t.mem = s.mem ∧
    t.readReg64 .x18 = s.readReg64 .x18 ∧
    t.status = s.status := by
  simp (config := {decide := true}) [pointers, move, runDecoded, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addImm, execAddSubImm, evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]

theorem pointers_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [pointers, move, addImm, execAddSubImm, evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execLogicalShift, evalLogical, State.writeReg, State.writeReg64,
    State.advancePC, pc, sp]

attribute [local irreducible] runDecoded framed pointed

theorem pointed_effect {base s} (c : Initial base s) : Pointed base s (pointed s) := by
  have f := framed_effect c
  obtain ⟨vpc,vstack,vinput,vdest,vkey,vdigest,vsignature,voutput,vorder,vmemory,vplatform,vlive⟩ := pointer_effect (framed s)
  unfold pointed
  refine ⟨vpc.trans ?_,
    vstack.trans ?_,
    vinput.trans ?_,
    vdest.trans ?_,
    vkey.trans ?_,
    vdigest.trans ?_,
    vsignature.trans ?_,
    voutput.trans ?_,
    vorder.trans ?_,
    vmemory,
    vplatform.trans ?_,
    vlive.trans ?_⟩
  all_goals simp (config := {decide := true}) [f.pc,f.stack,f.input,f.output,f.shared,f.target,f.live,c.live,f.platform,c.pc,BitVec.add_assoc]

end Crypto.Secp256k1.Verify.ARM64
