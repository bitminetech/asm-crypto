import Proofs.BlsG1Mul.ARMStandardFinishTrace
import Proofs.BlsG1Mul.ARMStandardFinish

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFp12Conjugate (slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

structure FinishInitOutcome (base : Word) (s : State) (acc : G1 Fp) : Prop where
  grants : FinishGrants s
  path : LinkedExecution base s (decodedEvents finishInitCode s) (finishInitZ s)
  stack : (finishInitZ s).sp = s.sp
  pc : (finishInitZ s).pc = base+404#64
  live : (finishInitZ s).status = .Running
  r19 : (finishInitZ s).readReg64 .x19 = s.readReg64 .x19
  r20 : (finishInitZ s).readReg64 .x20 = s.readReg64 .x20
  r21 : (finishInitZ s).readReg64 .x21 = s.readReg64 .x21
  r22 : (finishInitZ s).readReg64 .x22 = s.readReg64 .x22
  work : Workspace (finishInitZ s)
  addCode : AddCode base (finishInitZ s)
  output : FinishOutput base (Child.finish.entered (finishInitZ s))
  value : pointValue (finishInitZ s).mem (finishInitZ s).sp = coordinates acc
  infinity : pointValue (finishInitZ s).mem ((finishInitZ s).sp+144#64) = coordinates (G1.zero : G1 Fp)
  frame : ∀ a, ¬(activeStack s).Contains a → (finishInitZ s).mem.cells a = s.mem.cells a

theorem finish_init_ready {base : Word} {s : State} {acc : G1 Fp}
    (pc : s.pc = base+316#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (addCode : AddCode base s)
    (output : OutputResources base s) (current : pointValue s.mem s.sp = coordinates acc) :
    FinishInitOutcome base s acc := by
  have grants := finish_grants pc loaded live work addCode
  have path := finish_init_path pc loaded live grants
  obtain ⟨_,_,zero,stack,next,liveNext,regs,workNext,addNext,frame⟩ :=
    finish_infinity_ready pc loaded live work addCode
  let mid := finishInitZ s
  have r19 : mid.readReg64 .x19 = s.readReg64 .x19 := regs.regs 19#5 (by decide)
  have r20 : mid.readReg64 .x20 = s.readReg64 .x20 := regs.regs 20#5 (by decide)
  have r21 : mid.readReg64 .x21 = s.readReg64 .x21 := regs.regs 21#5 (by decide)
  have r22 : mid.readReg64 .x22 = s.readReg64 .x22 := regs.regs 22#5 (by decide)
  have outside (a : Word) (away : ¬(activeStack s).Contains a) : mid.mem.cells a = s.mem.cells a := by
    apply frame a; intro hit; apply away; rw [selected_slice] at hit
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) a hit
  have apart : (accRegion s).Disjoint (selectedRegion s) := by
    rw [acc_slice,selected_slice]
    exact slices_disjoint _ _ _ _ _ work.valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)
  have held : pointValue mid.mem s.sp = pointValue s.mem s.sp := by
    apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ (workspace_regions s work.valid).1
    intro a hit; exact frame a (fun other => apart a ⟨hit,other⟩)
  have accValue : pointValue mid.mem mid.sp = coordinates acc := by rw [stack,held]; exact current
  have infinity : pointValue mid.mem (mid.sp+144#64) = coordinates (G1.zero : G1 Fp) := by rw [stack]; exact zero
  have outRes := output.after path stack r19
  have childOut := outRes.entered next (path.keeps_code loaded) liveNext
  exact ⟨grants,path,stack,next,liveNext,r19,r20,r21,r22,workNext,addNext,childOut,accValue,infinity,outside⟩

#print axioms finish_init_ready
end Crypto.BlsG1Mul.ARM64.Standard
