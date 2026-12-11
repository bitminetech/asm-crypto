import Proofs.BlsG1InSubgroup.X86WrapperCompare

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def markerTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def inputMarkers : List Instr := [markerTest,⟨.setcc .e (.reg .r12),4⟩]
def productMarkers : List Instr := [markerTest,⟨.setcc .ne (.reg .r13),4⟩]
def compareMarkers : List Instr :=
  [markerTest,⟨.setcc .e (.reg .rax),3⟩,⟨.bin .and .b (.reg .r13) (.reg .rax),3⟩]

theorem markers_decoded (adx : Bool) :
    [71,74].map (wrapperAt adx) = inputMarkers.map some ∧
    [173,176].map (wrapperAt adx) = productMarkers.map some ∧
    [421,424,427].map (wrapperAt adx) = compareMarkers.map some := by
  cases adx <;> decide +kernel

private theorem tested_flag (s : Cpu) (live : s.ms = none) :
    (step markerTest s).flags.zf = (s.regs.get .rax == 0#64) := by
  rw [markerTest,step_test_reg_reg .q .rax .rax live]
  simp [Flags.logic,Flags.fromResult,Cpu.getReg,Value.isZero]

private theorem tested_live (s : Cpu) (live : s.ms = none) : (step markerTest s).ms = none := by
  rw [markerTest,step_test_reg_reg .q .rax .rax live]
  exact live

private theorem marker_effect (s : Cpu) (live : s.ms = none) (dst : GPR) (invert : Bool) (len : Nat) :
    let cc := if invert then Cc.ne else Cc.e
    let out := step ⟨.setcc cc (.reg dst),len⟩ (step markerTest s)
    out.getReg .b dst = boolWord ((s.regs.get .rax == 0#64) != invert) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 3#64 + BitVec.ofNat 64 len ∧
      ∀ r : GPR, r ≠ dst → out.regs.get r = s.regs.get r := by
  let cc := if invert then Cc.ne else Cc.e
  let tested := step markerTest s
  have active : tested.ms = none := tested_live s live
  have flag : tested.flags.zf = _ := tested_flag s live
  have testState := step_test_reg_reg (s := s) (len := 3) .q .rax .rax live
  have regs : tested.regs = s.regs := by change (step markerTest s).regs = _; rw [markerTest,testState]
  have mem : tested.mem = s.mem := by change (step markerTest s).mem = _; rw [markerTest,testState]
  have rip : tested.rip = s.rip + 3#64 := by change (step markerTest s).rip = _; rw [markerTest,testState]
  have condition : Cc.eval cc tested.flags = ((s.regs.get .rax == 0#64) != invert) := by
    cases invert <;> simp [cc,Cc.eval,flag]
  change (step ⟨.setcc cc (.reg dst),len⟩ tested).getReg .b dst = _ ∧ _
  rw [step_setcc_reg cc dst active]
  refine ⟨?_,mem,active,?_,?_⟩
  · simp [Cpu.getReg,Regs.get_set_same,condition,boolWord]
    cases (s.regs.get .rax == 0#64) <;> cases invert <;> rfl
  · rw [rip]
  · intro r kept
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm kept),regs]

theorem input_marker (s : Cpu) (live : s.ms = none) :
    (execute inputMarkers s).getReg .b .r12 = boolWord (s.regs.get .rax == 0#64) := by
  simpa using (marker_effect s live .r12 false 4).1

theorem product_marker (s : Cpu) (live : s.ms = none) :
    (execute productMarkers s).getReg .b .r13 = boolWord (s.regs.get .rax != 0#64) := by
  simpa using (marker_effect s live .r13 true 4).1

theorem compare_marker (s : Cpu) (live : s.ms = none) (finite : Bool)
    (marker : s.getReg .b .r13 = boolWord finite) :
    (execute compareMarkers s).getReg .b .r13 = boolWord (finite && (s.regs.get .rax == 0#64)) := by
  let t := step ⟨.setcc .e (.reg .rax),3⟩ (step markerTest s)
  have facts := marker_effect s live .rax false 3
  have low : t.getReg .b .rax = boolWord (s.regs.get .rax == 0#64) := by simpa using facts.1
  have kept : t.getReg .b .r13 = boolWord finite := by
    change Value.trunc .b (t.regs.get .r13) = _
    have saved : t.regs.get .r13 = s.regs.get .r13 := facts.2.2.2.2 .r13 (by decide)
    rw [saved]
    exact marker
  change (step ⟨.bin .and .b (.reg .r13) (.reg .rax),3⟩ t).getReg .b .r13 = _
  have tLive : t.ms = none := facts.2.2.1
  rw [step_and_reg_reg (s := t) .b .r13 .rax tLive,kept,low]
  simp only [Cpu.getReg,if_false,Bool.false_eq_true,Regs.get_set_same,Value.trunc_writeView,Value.trunc_trunc]
  cases finite <;> cases (s.regs.get .rax == 0#64) <;> decide +kernel

#print axioms markers_decoded
#print axioms input_marker
#print axioms product_marker
#print axioms compare_marker

theorem input_marker_frame (s : Cpu) (live : s.ms = none) :
    let out := execute inputMarkers s
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 7#64 ∧
      ∀ r : GPR, r ≠ .r12 → out.regs.get r = s.regs.get r := by
  have effect := (marker_effect s live .r12 false 4).2
  simpa only [BitVec.add_assoc] using effect

theorem product_marker_frame (s : Cpu) (live : s.ms = none) :
    let out := execute productMarkers s
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 7#64 ∧
      ∀ r : GPR, r ≠ .r13 → out.regs.get r = s.regs.get r := by
  have effect := (marker_effect s live .r13 true 4).2
  simpa only [BitVec.add_assoc] using effect

theorem compare_marker_frame (s : Cpu) (live : s.ms = none) :
    let out := execute compareMarkers s
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 9#64 ∧
      ∀ r : GPR, r ≠ .rax → r ≠ .r13 → out.regs.get r = s.regs.get r := by
  let u := step ⟨.setcc .e (.reg .rax),3⟩ (step markerTest s)
  have first := marker_effect s live .rax false 3
  have active : u.ms = none := first.2.2.1
  have unfolded : execute compareMarkers s = step ⟨.bin .and .b (.reg .r13) (.reg .rax),3⟩ u := rfl
  rw [unfolded,step_and_reg_reg (s := u) .b .r13 .rax active]
  refine ⟨first.2.1,active,?_,?_⟩
  · have pos : u.rip = s.rip + 3#64 + 3#64 := first.2.2.2.1
    rw [pos]
    bv_omega
  · intro r rax r13
    rw [Regs.get_set_ne _ _ _ _ r13.symm]
    exact first.2.2.2.2 r rax

end Crypto.BlsG1InSubgroup.X86_64
