import Proofs.BlsG1InSubgroup.RISCVChildLaunch

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG1Mul.Standard.RISCV64 (Image imagesAt EntryResources AmbientResult traceCount entryStack)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

structure ScalarPhaseInput (base : Addr) (again : Bool) (original s actual : CPU)
    (env : MemorySchedule (scopeAt base original).protected) (machine : Machine) (p : G1 Fp) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again)
  frame : s.reg 2#5 = original.reg 2#5 - 448#64
  input : s.reg 9#5 = original.reg 10#5
  stackValid : (fullStack original).Valid
  localCode : ScheduledCode env riscvInstructions base s
  liveCode : ScheduledCode env riscvInstructions base actual
  agreement : BorrowAgreement (scopeAt base original).protected s actual
  permission : ScopedPermissions (scopeAt base original) s.mem
  ram : ∀ p, (scopeAt base original).protected p → RAMWindow p 1
  resources : EntryResources (runDecoded (scalarEntry again) s)
  placement : ∀ r : Image,
    let child := runDecoded (scalarEntry again) s
    ChunkCodePlacement ((imagesAt child).bytes r) ((imagesAt child).address r) child.mem
  point : pointValue (runDecoded (scalarEntry again) s).mem ((runDecoded (scalarEntry again) s).reg 10#5) = coordinates p
  curve : onCurve p
  board : ScalarBoard machine
  state : StateAgrees machine actual

theorem retire_scalar_phase_pair {base : Addr} {again : Bool} {originalA originalB s t liveA liveB : CPU}
    {envA : MemorySchedule (scopeAt base originalA).protected}
    {envB : MemorySchedule (scopeAt base originalB).protected}
    {tick : Nat} {m n : Machine} {p q : G1 Fp}
    (a : ScalarPhaseInput base again originalA s liveA envA m p)
    (b : ScalarPhaseInput base again originalB t liveB envB n q)
    (sameSP : s.reg 2#5 = t.reg 2#5) (samePoint : s.reg 9#5 = t.reg 9#5)
    (align : base.toNat % 2 = 0) :
    let first := observations (scalarEntry again) s
    let childA := runDecoded (scalarEntry again) s
    let childB := runDecoded (scalarEntry again) t
    ∃ outA outB finishA finishB events,
      MixedRun envA tick m liveA (first ++ events) finishA outA ∧
      MixedRun envB tick n liveB (first ++ events) finishB outB ∧
      StateAgrees finishA outA ∧ StateAgrees finishB outB ∧
      SystemRegistersAgree m finishA ∧ SystemRegistersAgree n finishB ∧
      AmbientResult childA outA p ∧ AmbientResult childB outB q ∧ events.length = traceCount ∧
      (∀ e ∈ first ++ events, ∀ access ∈ e, CallAccess (scopeAt base originalA) (memoryEvent access)) ∧
      (∀ e ∈ first ++ events, ∀ access ∈ e, CallAccess (scopeAt base originalB) (memoryEvent access)) ∧
      (∀ addr, (scopeAt base originalA).protected addr → ¬(entryStack childA).Contains addr →
        ¬(pointRegion (childA.reg 12#5)).Contains addr → outA.mem.cells addr = s.mem.cells addr) ∧
      (∀ addr, (scopeAt base originalB).protected addr → ¬(entryStack childB).Contains addr →
        ¬(pointRegion (childB.reg 12#5)).Contains addr → outB.mem.cells addr = t.mem.cells addr) := by
  obtain ⟨m', launchA, dispatchA, viewA, hwA, sameA, _, grantA⟩ :=
    retire_scalar_launch (tick := tick) again a.pc align a.localCode a.liveCode a.agreement a.permission a.ram a.board a.state
  obtain ⟨n', launchB, dispatchB, viewB, hwB, sameB, _, grantB⟩ :=
    retire_scalar_launch (tick := tick) again b.pc align b.localCode b.liveCode b.agreement b.permission b.ram b.board b.state
  have callA := scalar_entry again base s a.pc
  have callB := scalar_entry again base t b.pc
  obtain ⟨heldA, writeA⟩ := scalar_scope_embedded a.frame a.input callA a.stackValid
  obtain ⟨heldB, writeB⟩ := scalar_scope_embedded b.frame b.input callB b.stackValid
  have borrowA := scalar_borrow_of_agreement sameA heldA writeA a.resources.loaded a.placement a.ram
  have borrowB := scalar_borrow_of_agreement sameB heldB writeB b.resources.loaded b.placement b.ram
  have publicArgs := scalar_same_public again base s t a.pc b.pc sameSP samePoint
  have sameEvents := scalar_launch_observations again (a.pc.trans b.pc.symm)
  obtain ⟨outA,outB,finishA,finishB,events,runA,runB,finalA,finalB,hardwareA,hardwareB,
    resultA,resultB,cost,childAccessA,childAccessB,frameA,frameB⟩ :=
    scalar_sail_pair (envA := envA) (envB := envB) (tick := tick + (observations (scalarEntry again) s).length)
      a.resources b.resources a.point b.point a.curve b.curve publicArgs borrowA borrowB
      (a.board.of_system hwA) (b.board.of_system hwB) viewA viewB
  rw [← sameEvents] at dispatchB grantB
  refine ⟨outA,outB,finishA,finishB,events, MixedRun.aes dispatchA ?_,MixedRun.aes dispatchB ?_,
    finalA,finalB,hwA.trans hardwareA,hwB.trans hardwareB,resultA,resultB,cost,?_,?_,?_,?_⟩
  · simpa only [List.append_nil] using MixedRun.scalar runA (MixedRun.nil _ _ _)
  · simpa only [List.append_nil] using MixedRun.scalar runB (MixedRun.nil _ _ _)
  · intro e member access included
    exact (List.mem_append.mp member).elim
      (fun h => grantA e h access included) (fun h => childAccessA e h access included)
  · intro e member access included
    exact (List.mem_append.mp member).elim
      (fun h => grantB e h access included) (fun h => childAccessB e h access included)
  · intro addr kept outsideStack outsidePoint
    exact (frameA addr kept outsideStack outsidePoint).trans (congrArg (·.cells addr) callA.memory)
  · intro addr kept outsideStack outsidePoint
    exact (frameB addr kept outsideStack outsidePoint).trans (congrArg (·.cells addr) callB.memory)

theorem scalar_phase_returns {base : Addr} {s out : CPU} {again : Bool} {p : G1 Fp}
    (pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again))
    (result : AmbientResult (runDecoded (scalarEntry again) s) out p) :
    out.pc = base + BitVec.ofNat 64 (scalarCallOffset again + 4) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
    out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 ∧ out.reg 19#5 = s.reg 19#5 := by
  have entry := scalar_entry again base s pc
  have checks : keeps (scalarEntry again) ([3#5,4#5,9#5,18#5,19#5] : List Crypto.RISCV64.Reg) = true := by
    cases again <;> decide +kernel
  have keep (r : Crypto.RISCV64.Reg) (held : r ∈ ([3#5,4#5,9#5,18#5,19#5] : List Crypto.RISCV64.Reg)) :=
    keeps_regs checks s r held
  have saved9 : out.reg 9#5 = (runDecoded (scalarEntry again) s).reg 9#5 := result.returns.saved ⟨2,by decide⟩
  have saved18 : out.reg 18#5 = (runDecoded (scalarEntry again) s).reg 18#5 := result.returns.saved ⟨3,by decide⟩
  have saved19 : out.reg 19#5 = (runDecoded (scalarEntry again) s).reg 19#5 := result.returns.saved ⟨4,by decide⟩
  exact ⟨result.returns.pc.trans entry.link,result.returns.sp.trans entry.stack,
    result.platform.1.trans (keep 3#5 (by decide)),result.platform.2.trans (keep 4#5 (by decide)),
    saved9.trans (keep 9#5 (by decide)),saved18.trans (keep 18#5 (by decide)),saved19.trans (keep 19#5 (by decide))⟩

theorem scalar_first_output_is_second_input {base : Addr} {s middle : CPU} {p : G1 Fp}
    (pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset false)) (curve : onCurve p)
    (firstResult : AmbientResult (runDecoded (scalarEntry false) s) middle p) :
    let first := runDecoded (scalarEntry false) s
    let second := runDecoded (scalarEntry true) middle
    let intermediate := Crypto.BlsG1Mul.reference (readLimbs first.mem (first.reg 11#5)).value p
    pointValue second.mem (second.reg 10#5) = coordinates intermediate ∧ onCurve intermediate := by
  let first := runDecoded (scalarEntry false) s
  let second := runDecoded (scalarEntry true) middle
  have resumed := scalar_phase_returns pc firstResult
  have nextPC : middle.pc = base + BitVec.ofNat 64 (scalarSetupOffset true) := resumed.1
  have firstEntered := scalar_entry false base s pc
  have secondEntered := scalar_entry true base middle nextPC
  have sameAddress : second.reg 10#5 = first.reg 12#5 := by
    have secondPoint : second.reg 10#5 = middle.reg 2#5 + 144#64 := secondEntered.point
    have firstOutput : first.reg 12#5 = s.reg 2#5 + 144#64 := firstEntered.output
    rw [secondPoint,resumed.2.1,firstOutput]
  refine ⟨?_,Crypto.BlsG1Mul.reference_on_curve _ p curve⟩
  rw [sameAddress,show second.mem = middle.mem from secondEntered.memory]
  exact firstResult.value

#print axioms retire_scalar_phase_pair
#print axioms scalar_phase_returns
#print axioms scalar_first_output_is_second_input

end Crypto.BlsG1InSubgroup.RISCV64
