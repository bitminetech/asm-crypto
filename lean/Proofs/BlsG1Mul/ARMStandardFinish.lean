import Proofs.BlsG1Mul.ARMStandardFinishInfinity
import Proofs.BlsG1Mul.ARMStandardOutputResources
import Proofs.BlsG1Mul.ARMStandardReturnSaved
import Proofs.BlsG1Mul.ARMStandardChosenReady

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFp12Conjugate (slice_inside slices_disjoint)
open EthLib.Cryptography.Bls (Fp G1)

theorem finish {base : Word} {s : State} {acc : G1 Fp}
    (pc : s.pc = base+316#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (addCode : AddCode base s)
    (output : OutputResources base s) (current : pointValue s.mem s.sp = coordinates acc) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem (s.readReg64 .x19) = coordinates (acc.add G1.zero) ∧
      out.sp = s.sp ∧ out.pc = base+420#64 ∧ out.status = .Running ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      ∀ a, ¬(activeStack s).Contains a → ¬(outputRegion s).Contains a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨ev,path,zero,stack,next,liveNext,regs,workNext,addNext,frame⟩ :=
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
    rw [acc_slice, selected_slice]
    exact slices_disjoint _ _ _ _ _ work.valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)
  have held : pointValue mid.mem s.sp = pointValue s.mem s.sp := by
    apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ (workspace_regions s work.valid).1
    intro a hit; exact frame a (fun other => apart a ⟨hit,other⟩)
  have accValue : pointValue mid.mem mid.sp = coordinates acc := by rw [stack,held]; exact current
  have infinity : pointValue mid.mem (mid.sp+144#64) = coordinates (G1.zero : G1 Fp) := by rw [stack]; exact zero
  have outRes := output.after path stack r19
  have childOut := outRes.entered next (path.keeps_code loaded) liveNext
  obtain ⟨out,evChild,child,value,returned,childFrame⟩ :=
    finish_group next (path.keeps_code loaded) liveNext addNext workNext childOut accValue infinity
  have prep := Child.prepared .finish next
  have stackOut : out.sp = s.sp := returned.stack.trans (prep.stack.trans stack)
  have pcOut : out.pc = base+420#64 := returned.returns.trans prep.link
  have saved := child_return_saved .finish mid out returned
  have frameOut (a : Word) (awayStack : ¬(activeStack s).Contains a)
      (awayOut : ¬(outputRegion s).Contains a) : out.mem.cells a = s.mem.cells a := by
    apply (childFrame a ?_).trans (outside a awayStack)
    intro hit; rcases hit with hit | hit
    · change (pointRegion ((Child.finish.entered mid).readReg64 .x2)).Contains a at hit
      rw [prep.result (by decide)] at hit
      simp only [if_true] at hit
      change (pointRegion (mid.readReg64 .x19)).Contains a at hit
      rw [r19] at hit
      exact awayOut hit
    · change (BlsG1Add.Standard.ARM64.stackRegion (Child.finish.entered mid)).Contains a at hit
      rw [show BlsG1Add.Standard.ARM64.stackRegion (Child.finish.entered mid) = BlsG1Add.Standard.ARM64.stackRegion s by
        unfold BlsG1Add.Standard.ARM64.stackRegion; rw [prep.stack,stack],add_stack_slice] at hit
      exact awayStack (slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) a hit)
  refine ⟨out,ev++evChild,path.append child,?_,stackOut,pcOut,returned.live,
    saved.1.trans r19,saved.2.1.trans r20,saved.2.2.1.trans r21,saved.2.2.2.trans r22,frameOut⟩
  rwa [r19] at value

#print axioms finish
end Crypto.BlsG1Mul.ARM64.Standard
