import Proofs.BlsG1Mul.ARMStandardInfinityReady
import Proofs.BlsG1Mul.ARMStandardSelectionPreserve
import Proofs.BlsG1Mul.ARMStandardInputStable

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFp12Conjugate (slice_inside slices_disjoint)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open EthLib.Cryptography.Bls (Fp G1)

theorem infinity_resources {base : Word} {s : State}
    (pc : s.pc = base+148#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (addCode : AddCode base s)
    (doubleCode : DoubleCode base s) (res : SelectionResources s) :
    ∃ events, LinkedExecution base s events (initZ s) ∧
      pointValue (initZ s).mem (s.sp+144#64) = coordinates (G1.zero : G1 Fp) ∧
      pointValue (initZ s).mem s.sp = pointValue s.mem s.sp ∧
      pointValue (initZ s).mem (s.sp+288#64) = pointValue s.mem (s.sp+288#64) ∧
      (initZ s).sp = s.sp ∧ (initZ s).pc = base+236#64 ∧ (initZ s).status = .Running ∧
      (initZ s).readReg64 .x19 = s.readReg64 .x19 ∧
      (initZ s).readReg64 .x20 = s.readReg64 .x20 ∧
      (initZ s).readReg64 .x21 = s.readReg64 .x21 ∧
      (initZ s).readReg64 .x22 = s.readReg64 .x22 ∧
      Workspace (initZ s) ∧ DoubleCode base (initZ s) ∧ AddCode base (initZ s) ∧
      SelectionResources (initZ s) ∧
      ∀ p, ¬(activeStack s).Contains p → (initZ s).mem.cells p = s.mem.cells p := by
  obtain ⟨events,path,value,stack,next,liveOut,regs,workOut,addOut,frame⟩ := infinity_ready pc loaded live work addCode
  have r19 : (initZ s).readReg64 .x19 = s.readReg64 .x19 := regs.regs 19#5 (by decide)
  have r20 : (initZ s).readReg64 .x20 = s.readReg64 .x20 := regs.regs 20#5 (by decide)
  have r21 : (initZ s).readReg64 .x21 = s.readReg64 .x21 := regs.regs 21#5 (by decide)
  have r22 : (initZ s).readReg64 .x22 = s.readReg64 .x22 := regs.regs 22#5 (by decide)
  have outside (p : Word) (away : ¬(activeStack s).Contains p) : (initZ s).mem.cells p = s.mem.cells p := by
    apply frame p
    intro hit; apply away
    rw [selected_slice] at hit
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) p hit
  have disjoint : (accRegion s).Disjoint (selectedRegion s) := by
    rw [acc_slice, selected_slice]
    exact slices_disjoint _ _ _ _ _ work.valid (by decide) (by change _ ≤ 1856; decide) (by decide) (by decide)
  have acc : pointValue (initZ s).mem s.sp = pointValue s.mem s.sp := by
    apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ (workspace_regions s work.valid).1
    intro p hit
    exact frame p (fun saved => disjoint p ⟨hit,saved⟩)
  have temp : pointValue (initZ s).mem (s.sp+288#64) = pointValue s.mem (s.sp+288#64) := by
    have regions := workspace_regions s work.valid
    apply Crypto.BlsG1Add.Standard.ARM64.point_agrees _ _ _ regions.2.2.1
    intro p hit
    exact frame p (fun selected => regions.2.2.2.2.2.1 p ⟨selected,hit⟩)
  exact ⟨events,path,value,acc,temp,stack,next,liveOut,r19,r20,r21,r22,workOut,
    double_code_after path stack outside doubleCode,addOut,res.after path stack r20 r22,outside⟩

#print axioms infinity_resources
end Crypto.BlsG1Mul.ARM64.Standard
