import Proofs.BlsCoreVerifyPoint.ARMBranches

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.ARM64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure PredicateLoaded (s t : State) : Prop where
  flag : t.readReg64 .x9 = s.mem.read64 (s.sp)
  regs : ∀ r, r ≠ .x9 → t.readReg64 r = s.readReg64 r
  pc : t.pc = s.pc + 4#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

theorem predicate_effect (s : State) (aligned : s.spAligned = true)
    (read : s.mem.canRead (s.sp) 8 = true) :
    PredicateLoaded s (runDecoded readTest s) := by
  constructor <;>
    simp (config := {decide := true}) [readTest, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, aligned, read]
  intro r hr
  cases r with
  | gpr i =>
    have hi : i ≠ 9#5 := fun h => hr (by rw [h])
    simp [hi]
  | _ => rfl


def subgroupBranch : Arm64.Instr := .cbz .W64 false .x9 240
def subgroupNext (accepted : Bool) : Address := if accepted then 92 else 328

theorem subgroup_checked : checkStraightLine program 84 (readTest ++ [subgroupBranch]) = true := by
  decide +kernel

theorem predicate_path {base : Address} {s : State}
    (pc : s.pc = base + 84#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (read : s.mem.canRead s.sp 8 = true) :
    let u := runDecoded readTest s
    let dest := base + subgroupNext (s.mem.read64 s.sp != 0#64)
    LinkedExecution (imageAt base) s
      [⟨s.pc, base + 88#64, s.sp, s.sp, [⟨false, s.sp + 0#64, 8⟩]⟩, ⟨base + 88#64, dest, s.sp, s.sp, []⟩]
      (u.setPC dest) := by
  let u := runDecoded readTest s
  have facts := predicate_effect s aligned read
  have pos : u.pc = base + 88#64 := by rw [show u.pc = _ from facts.pc,pc,BitVec.add_assoc]; rfl
  have flag : u.readReg64 .x9 = s.mem.read64 s.sp := facts.flag
  let dest := base + subgroupNext (s.mem.read64 s.sp != 0#64)
  have target : execute subgroupBranch u = u.setPC dest := by
    rw [subgroupBranch,compare_branch_state,flag]
    cases h : s.mem.read64 s.sp != 0#64 <;>
      simp [dest,subgroupNext,h,pos,State.advancePC,State.setPC,BitVec.add_assoc]
  have running : (runDecoded (readTest ++ [subgroupBranch]) s).status = .Running := by
    change (execute subgroupBranch u).status = _
    rw [target]
    exact facts.live.trans live
  obtain ⟨_,path⟩ := fragment_replay subgroup_checked pc loaded running
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted subgroup_checked)
  rw [replay_observes path] at linked
  change LinkedExecution (imageAt base) s
    [⟨s.pc,u.pc,s.sp,u.sp,[⟨false,s.sp + 0#64,8⟩]⟩,⟨u.pc,(execute subgroupBranch u).pc,u.sp,(execute subgroupBranch u).sp,[]⟩]
    (execute subgroupBranch u) at linked
  rw [target] at linked
  change LinkedExecution (imageAt base) s
    [⟨s.pc,u.pc,s.sp,u.sp,[⟨false,s.sp + 0#64,8⟩]⟩,⟨u.pc,dest,u.sp,u.sp,[]⟩] (u.setPC dest) at linked
  rw [pos,show u.sp = _ from facts.stack] at linked
  exact linked

#print axioms predicate_effect
#print axioms subgroup_checked
#print axioms predicate_path

end Crypto.BlsCoreVerifyPoint.ARM64.Wrapper
