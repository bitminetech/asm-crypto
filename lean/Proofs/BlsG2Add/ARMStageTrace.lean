import Proofs.BlsG2Add.ARMPlanRun
import Proofs.BlsFp2MulStandard.ARMTrace
import Proofs.BlsFp2AddStandard.ARMTrace
import Proofs.BlsFp2SubStandard.ARMTrace
import Proofs.BlsFp2SquareStandard.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Add.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsG2Double (Callee)
open Crypto.Kzg.FrSub.ARM64 (trace_of_public_for)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment call_observation_public)

private theorem args_checked (stage : Stage) :
    checkPublicFragment [19,20,21] (arguments stage) = true := by
  rcases stage with ⟨op, i, lhs, rhs⟩
  by_cases unary : (Stage.mk op i lhs rhs).callee = .square <;>
    cases lhs <;> cases rhs <;> simp only [arguments, unary, if_true, if_false] <;> rfl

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

private theorem child_events {base : Word} {which : Callee} {s t outputS outputT : Arm64.State}
    {traceS traceT : List InstructionObservation}
    (walkS : ChildTrace base s outputS which traceS) (walkT : ChildTrace base t outputT which traceT)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : s.readReg64 .x0 = t.readReg64 .x0)
    (output : s.readReg64 (if which = .square then .x1 else .x2) =
      t.readReg64 (if which = .square then .x1 else .x2))
    (right : which ≠ .square → s.readReg64 .x1 = t.readReg64 .x1)
    (lr : s.readReg64 .lr = t.readReg64 .lr) : traceS = traceT := by
  cases walkS with
  | add a ha r => cases walkT with
    | add b hb q =>
      exact BlsFp2AddStandard.ARM64.paired_trace r q
        (ha.symm ▸ hb.symm ▸ called_public pc sp left (right (by decide)) output lr)
  | sub a ha r => cases walkT with
    | sub b hb q =>
      exact BlsFp2SubStandard.ARM64.paired_trace r q
        (ha.symm ▸ hb.symm ▸ called_public pc sp left (right (by decide)) output lr)
  | mul r => cases walkT with
    | mul q =>
      exact BlsFp2MulStandard.ARM64.public_trace r q (called_public pc sp left (right (by decide)) output lr)
  | square a ha r => cases walkT with
    | square b hb q =>
      exact BlsFp2SquareStandard.ARM64.public_trace a b
        (ha.symm ▸ hb.symm ▸ ⟨pc, sp, left, output, lr⟩) (ha.symm ▸ r) (hb.symm ▸ q)

theorem stage_events {base : Word} {stage : Stage} {offset : Nat} {initialS initialT s t : Arm64.State}
    {traceS traceT : List InstructionObservation}
    (same : layout initialS = layout initialT) (enough : 4 * (arguments stage).length ≤ offset)
    (locationS : AtWrapper base initialS s (offset - 4 * (arguments stage).length)) (locationT : AtWrapper base initialT t (offset - 4 * (arguments stage).length))
    (walkS : StageReplay base stage offset s traceS) (walkT : StageReplay base stage offset t traceT) :
    traceS = traceT := by
  have pc := locationS.pc.trans locationT.pc.symm
  have sp := locationS.pointers.work.trans
    ((congrArg Layout.work same).trans locationT.pointers.work.symm)
  have dst := locationS.pointers.dst.trans
    ((congrArg Layout.destination same).trans locationT.pointers.dst.symm)
  have p := locationS.pointers.first.trans
    ((congrArg Layout.first same).trans locationT.pointers.first.symm)
  have q := locationS.pointers.second.trans
    ((congrArg Layout.second same).trans locationT.pointers.second.symm)
  have shared : PublicRegisters [19,20,21] s t := by
    refine ⟨pc, sp, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    exacts [p,q,dst]
  have setupS := argument_effect _ stage s locationS.pointers
  have setupT := argument_effect _ stage t locationT.pointers
  have preparedPC := setupS.pc.trans ((congrArg (· + BitVec.ofNat 64 (4 * (arguments stage).length)) pc).trans setupT.pc.symm)
  have preparedSP := setupS.pointers.work.trans
    ((congrArg Layout.work same).trans setupT.pointers.work.symm)
  obtain ⟨ptrS, dstS, oneS, twoS, _, _, pcS, lrS⟩ :=
    entered_effect _ stage s locationS.pointers base offset enough locationS.pc
  obtain ⟨ptrT, dstT, oneT, twoT, _, _, pcT, lrT⟩ :=
    entered_effect _ stage t locationT.pointers base offset enough locationT.pc
  obtain ⟨headS, tailS, firstS, secondS, totalS⟩ := walkS.fragments
  obtain ⟨headT, tailT, firstT, secondT, totalT⟩ := walkT.fragments
  have args := args_checked stage
  have noFlags : Crypto.AES128CTR.ARM64.needsFlags (arguments stage) = false := by
    rcases stage with ⟨op, i, lhs, rhs⟩
    by_cases unary : (Stage.mk op i lhs rhs).callee = .square <;>
      cases lhs <;> cases rhs <;> simp only [arguments, unary, if_true, if_false] <;> rfl
  have head := (replay_public firstS firstT shared (fun h => by rw [noFlags] at h; cases h) args).1
  have jump := call_observation_public (BitVec.ofInt 64 (delta stage.callee - offset)) preparedPC preparedSP
  have tail := child_events secondS secondT (pcS.trans pcT.symm)
    (ptrS.work.trans ((congrArg Layout.work same).trans ptrT.work.symm))
    (oneS.trans ((congrArg (fun l => (operandRegion l stage.left).base) same).trans oneT.symm))
    (by
      have h := dstS.trans ((congrArg (fun l => (workSlot l stage.output).base) same).trans dstT.symm)
      split <;> rename_i u <;> simpa [u] using h)
    (fun binary => (twoS binary).trans ((congrArg (fun l => (operandRegion l stage.right).base) same).trans (twoT binary).symm))
    (lrS.trans lrT.symm)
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

end Crypto.BlsG2Add.ARM64
