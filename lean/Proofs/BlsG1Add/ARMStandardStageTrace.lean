import Proofs.BlsG1Add.ARMStandardPlanRun
import Proofs.BlsG1Double.ARMStandardStageTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64 (layout)
open Crypto.BlsG1Double (Operation)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment call_observation_public)

private theorem args_checked (stage : Stage) :
    checkPublicFragment [19,20,21] (arguments stage) = true := by
  rcases stage with ⟨_, _, lhs, rhs⟩
  cases lhs <;> cases rhs <;> rfl

private theorem called_public {s t : Arm64.State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (out : s.readReg64 .x0 = t.readReg64 .x0) (a : s.readReg64 .x1 = t.readReg64 .x1)
    (b : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters [0,1,2,30] s t := by
  refine ⟨pc, stack, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  exacts [out, a, b, lr]

private theorem child_events {base : Word} {op : Operation} {s t outputS outputT : Arm64.State}
    {traceS traceT : List InstructionObservation}
    (walkS : Replay ((child op).program base) s (childCode op) traceS outputS)
    (walkT : Replay ((child op).program base) t (childCode op) traceT outputT)
    (same : PublicRegisters [0,1,2,30] s t) : traceS = traceT := by
  cases op
  · exact Crypto.BlsFpAdd.ARM64.Standard.public_trace walkS walkT same
  · exact Crypto.BlsFpSub.ARM64.Standard.public_trace walkS walkT same
  · exact Crypto.BlsFpMul.ARM64.StandardPublic.public_trace walkS walkT same

theorem stage_events {base : Word} {stage : Stage} {offset : Nat} {initialS initialT s t : Arm64.State}
    {traceS traceT : List InstructionObservation}
    (same : layout initialS = layout initialT) (enough : 12 ≤ offset)
    (locationS : AtWrapper base initialS s (offset-12)) (locationT : AtWrapper base initialT t (offset-12))
    (walkS : StageReplay base stage offset s traceS) (walkT : StageReplay base stage offset t traceT) :
    traceS = traceT := by
  have pc := locationS.pc.trans locationT.pc.symm
  have sp := locationS.pointers.work.trans
    ((congrArg Layout.work same).trans locationT.pointers.work.symm)
  have dst := locationS.pointers.dst.trans
    ((congrArg Layout.destination same).trans locationT.pointers.dst.symm)
  have first := locationS.pointers.first.trans
    ((congrArg Layout.first same).trans locationT.pointers.first.symm)
  have second := locationS.pointers.second.trans
    ((congrArg Layout.second same).trans locationT.pointers.second.symm)
  have shared : PublicRegisters [19,20,21] s t := by
    refine ⟨pc, sp, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    exacts [first,second,dst]
  have setupS := argument_effect _ stage s locationS.pointers
  have setupT := argument_effect _ stage t locationT.pointers
  have preparedPC := setupS.pc.trans ((congrArg (·+12#64) pc).trans setupT.pc.symm)
  have preparedSP := setupS.pointers.work.trans
    ((congrArg Layout.work same).trans setupT.pointers.work.symm)
  obtain ⟨ptrS, dstS, oneS, twoS, _, _, pcS, lrS⟩ :=
    entered_effect _ stage s locationS.pointers base offset enough locationS.pc
  obtain ⟨ptrT, dstT, oneT, twoT, _, _, pcT, lrT⟩ :=
    entered_effect _ stage t locationT.pointers base offset enough locationT.pc
  have common := called_public (pcS.trans pcT.symm)
    (ptrS.work.trans ((congrArg Layout.work same).trans ptrT.work.symm))
    (oneS.trans ((congrArg (fun l => (stage.left.region l).base) same).trans oneT.symm))
    (twoS.trans ((congrArg (fun l => (stage.right.region l).base) same).trans twoT.symm))
    (dstS.trans ((congrArg (fun l => (workSlot l stage.output).base) same).trans dstT.symm))
    (lrS.trans lrT.symm)
  obtain ⟨headS, tailS, firstS, secondS, totalS⟩ := walkS.fragments
  obtain ⟨headT, tailT, firstT, secondT, totalT⟩ := walkT.fragments
  have noFlags : Crypto.AES128CTR.ARM64.needsFlags (arguments stage) = false := by
    rcases stage with ⟨_, _, lhs, rhs⟩
    cases lhs <;> cases rhs <;> rfl
  have head := (replay_public firstS firstT shared (fun h => by rw [noFlags] at h; cases h)
    (args_checked stage)).1
  have jump := call_observation_public (BitVec.ofInt 64 (delta stage.operation-offset)) preparedPC preparedSP
  have tail := child_events secondS secondT common
  rw [totalS,totalT,head,tail]
  exact congrArg (fun o => headT ++ [o] ++ tailT) jump

theorem plan_events {base : Word} {is it s t outS outT : Arm64.State} {plan : List (Stage × Nat)}
    {traceS traceT : List InstructionObservation}
    (same : layout is = layout it)
    (walkS : StagesReplay base is plan s traceS outS)
    (walkT : StagesReplay base it plan t traceT outT) : traceS = traceT := by
  induction walkS generalizing t traceT outT with
  | nil => cases walkT; rfl
  | cons loc enough piece rest ih =>
    cases walkT with
    | cons other _ branch later =>
      rw [stage_events same enough loc other piece branch, ih later]

end Crypto.BlsG1Add.Standard.ARM64
