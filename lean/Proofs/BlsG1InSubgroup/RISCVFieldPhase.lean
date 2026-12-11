import Proofs.BlsG1InSubgroup.RISCVLaunchAmbient
import Proofs.BlsG1InSubgroup.RISCVFieldOwnership

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

structure FieldPhaseInput (base : Addr) (i : Fin 10) (original s actual : CPU)
    (env : MemorySchedule (scopeAt base original).protected) (machine : Machine) : Prop where
  pc : s.pc = base + (fieldSite i).offset
  stack : s.reg 2#5 = original.reg 2#5 - 448#64
  input : s.reg 9#5 = original.reg 10#5
  stackValid : (fullStack original).Valid
  pointValid : (originalPoint original).Valid
  localCode : ScheduledCode env riscvInstructions base s
  liveCode : ScheduledCode env riscvInstructions base actual
  agreement : BorrowAgreement (scopeAt base original).protected s actual
  ram : ∀ p, (scopeAt base original).protected p → RAMWindow p 1
  board : ScalarBoard machine
  state : StateAgrees machine actual

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall (Call CallResult scope codeRegion stagedCode)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

private abbrev image := Crypto.BlsFpMul.Standard.riscvInstructions

theorem retire_phase {base : Addr} {i : Fin 10} {original s actual : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine}
    (inputs : FieldPhaseInput base i original s actual env machine)
    (align : base.toNat % 2 = 0)
    (call : Call (productAnchor base original).pc)
    (launched : call.cpu = runDecoded (fieldLaunch i) s)
    (liveImage : ScheduledCode env image (productAnchor base original).pc actual) :
    let first := observations (fieldLaunch i) s
    ∃ final out events, MixedRun env tick machine actual (first ++ events) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      CallResult call out ∧
      BorrowAgreement (scopeAt base original).protected (Crypto.Poly1305.RISCV64.execute stagedCode call.cpu) out ∧
      (events = Crypto.Poly1305.RISCV64.observations stagedCode call.cpu) ∧
      (∀ e ∈ first ++ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a)) ∧
      ∀ addr, (scopeAt base original).protected addr → ¬(stackRegion call.cpu).Contains addr →
        ¬(Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion call.cpu).Contains addr → out.mem.cells addr = s.mem.cells addr := by
  obtain ⟨middle,live,firstRun,current,hw,agree,memory,firstAccess⟩ :=
    retire_field_launch_ambient (tick := tick) i inputs.pc align inputs.localCode inputs.liveCode inputs.agreement
      inputs.ram inputs.board inputs.state
  let target := (productAnchor base original).pc
  have addresses : FieldEntry i base s call.cpu := launched ▸ (field_entry i base s inputs.pc)
  have same : BorrowAgreement (scopeAt base original).protected call.cpu live := launched ▸ agree
  have held := (product_scope_embedded inputs.stack inputs.input addresses.toFieldArguments
    call.pc inputs.stackValid inputs.pointValid)
  have childScope : ∀ p, (scope target call.cpu).protected p → (scopeAt base original).protected p := by
    intro p hp
    apply held.1
    rwa [call.pc]
  have exclusive : ∀ p, (scope target call.cpu).exclusive p → (scopeAt base original).exclusive p := by
    intro p hp
    apply held.2
    rwa [call.pc]
  have heldCode (j : Nat) (inside : j < byteLength image + 2) :
      (scopeAt base original).protected (target + BitVec.ofNat 64 j) := by
    apply childScope
    apply Or.inl
    apply Or.inl
    exact caller_region_contains_offset (codeRegion target) call.codeValid j inside
  have code := code_after_child liveImage (fun j hj => memory _ (heldCode j hj))
  have registers : RegistersAgree middle call.cpu := by
    refine ⟨current.regs.pc.trans (congrArg some same.pc.symm),?_⟩
    intro r
    unfold Crypto.RISCV64.CPU.reg
    rw [same.registers]
    exact current.regs.gprs r
  have owned := Product.ambient_ownership call (inputs.board.of_system hw) registers
    ⟨code.place.window,call.executable,code.place.packed⟩ (fun p h => inputs.ram p (childScope p h))
  have rights : ∀ e ∈ Crypto.Poly1305.RISCV64.observations stagedCode call.cpu, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
    intro e he a ha
    obtain ⟨rd,wr,rel,prot⟩ := owned e he a ha
    exact ⟨fun p h => childScope p (rd p h), fun p h => exclusive p (wr p h),rel,prot⟩
  obtain ⟨events,final,out,lastRun,done,stable,result,childAgreement,lastAccess,_,trace,frame⟩ :=
    Product.retire (tick := tick + (observations (fieldLaunch i) s).length) call rights
      same childScope code.image code.place heldCode inputs.ram (inputs.board.of_system hw) current
  refine ⟨final,out,events,MixedRun.aes firstRun ?_,done,hw.trans stable,result,childAgreement,trace,?_,?_⟩
  · simpa only [List.append_nil] using MixedRun.poly lastRun (MixedRun.nil _ _ _)
  · intro e member a included
    exact (List.mem_append.mp member).elim (fun h => firstAccess e h a included) (fun h => lastAccess e h a included)
  · intro addr held outsideStack outsideResult
    exact (frame addr held outsideStack outsideResult).trans (congrArg (·.cells addr) addresses.memory)

theorem phase_observations_public (i : Fin 10) {base : Addr} {s t : CPU}
    (sPC : s.pc = base + (fieldSite i).offset) (tPC : t.pc = base + (fieldSite i).offset)
    (stack : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) :
    observations (fieldLaunch i) s ++ Crypto.Poly1305.RISCV64.observations stagedCode (runDecoded (fieldLaunch i) s) =
    observations (fieldLaunch i) t ++ Crypto.Poly1305.RISCV64.observations stagedCode (runDecoded (fieldLaunch i) t) := by
  rw [field_launch_public i (sPC.trans tPC.symm),
    Product.observations_public (field_entry_public (field_entry i base s sPC) (field_entry i base t tPC) stack point)]

#print axioms retire_phase
#print axioms phase_observations_public

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard (Call Result codeRegion fullCode)

private abbrev image := Crypto.BlsFpAdd.StandardImage.riscvInstructions

theorem retire_phase {base : Addr} {i : Fin 10} {original s actual : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine}
    (inputs : FieldPhaseInput base i original s actual env machine)
    (align : base.toNat % 2 = 0)
    (call : Call (sumBase base))
    (launched : call.cpu = runDecoded (fieldLaunch i) s)
    (liveImage : ScheduledCode env image (sumBase base) actual) :
    let events := observations (fieldLaunch i) s ++ observations fullCode call.cpu
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ Result call out ∧
      BorrowAgreement (scopeAt base original).protected (Crypto.P256.ModAdd.RISCV64.execute fullCode call.cpu) out ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a)) ∧
      ∀ addr, (scopeAt base original).protected addr →
        ¬(Crypto.Baseline.Region.mk (call.cpu.reg 12#5) 48).Contains addr → out.mem.cells addr = s.mem.cells addr := by
  obtain ⟨middle,live,firstRun,current,hw,agree,memory,firstAccess⟩ :=
    retire_field_launch_ambient (tick := tick) i inputs.pc align inputs.localCode inputs.liveCode inputs.agreement
      inputs.ram inputs.board inputs.state
  have addresses : FieldEntry i base s call.cpu := launched ▸ (field_entry i base s inputs.pc)
  have same : BorrowAgreement (scopeAt base original).protected call.cpu live := launched ▸ agree
  have held := (sum_scope_embedded inputs.stack inputs.input addresses.toFieldArguments
    inputs.stackValid inputs.pointValid)
  have heldCode (j : Nat) (inside : j < byteLength image + 2) :
      (scopeAt base original).protected (sumBase base + BitVec.ofNat 64 j) := by
    apply held.1
    apply Or.inl
    apply Or.inl
    exact caller_region_contains_offset (codeRegion (sumBase base)) call.codeValid j inside
  have code := code_after_child liveImage (fun j hj => memory _ (heldCode j hj))
  have owned := Sum.ambient_ownership call
  have rights : ∀ e ∈ observations fullCode call.cpu, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
    intro e he a ha
    obtain ⟨rd,wr,rel,prot⟩ := owned e he a ha
    exact ⟨fun p h => held.1 p (rd p h), fun p h => held.2 p (wr p h),rel,prot⟩
  obtain ⟨final,out,lastRun,done,stable,result,childAgreement,lastAccess,frame⟩ :=
    Sum.retire (tick := tick + (observations (fieldLaunch i) s).length) call rights
      same held.1 code inputs.ram (inputs.board.of_system hw) current
  refine ⟨final,out,MixedRun.aes firstRun ?_,done,hw.trans stable,result,childAgreement,?_,?_⟩
  · simpa only [List.append_nil] using MixedRun.aes lastRun (MixedRun.nil _ _ _)
  · intro e member a included
    exact (List.mem_append.mp member).elim (fun h => firstAccess e h a included) (fun h => lastAccess e h a included)
  · intro addr held outsideResult
    exact (frame addr held outsideResult).trans (congrArg (·.cells addr) addresses.memory)

theorem phase_observations_public (i : Fin 10) {base : Addr} {s t : CPU}
    (sPC : s.pc = base + (fieldSite i).offset) (tPC : t.pc = base + (fieldSite i).offset)
    (stack : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) :
    observations (fieldLaunch i) s ++ observations fullCode (runDecoded (fieldLaunch i) s) =
    observations (fieldLaunch i) t ++ observations fullCode (runDecoded (fieldLaunch i) t) := by
  rw [field_launch_public i (sPC.trans tPC.symm),
    Sum.observations_public (field_entry_public (field_entry i base s sPC) (field_entry i base t tPC) stack point)]

#print axioms retire_phase
#print axioms phase_observations_public

end Sum
end Crypto.BlsG1InSubgroup.RISCV64
