import Proofs.BlsG1InSubgroup.RISCVScalarSeed
import Proofs.BlsG1InSubgroup.RISCVEntryValues
import Proofs.BlsG1InSubgroup.RISCVComparisonRun
import Proofs.BlsG1InSubgroup.RISCVScheduleCount

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_write_of_bytes)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsG1Double (pointValue onCurve)
open EthLib.Cryptography.Bls (blsX Fp G1)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

attribute [local irreducible] runDecoded observations

structure RunInput (base : Addr) (s : CPU)
    (env : MemorySchedule (scopeAt base s).protected) (m : Machine) (p : G1 Fp) : Prop where
  entry : EntryContext base s env m
  pc : s.pc = base
  aligned : base.toNat % 8 = 0
  scalar : ScalarFixedResources base s
  scalarValue : ScalarLiteralLoaded base s
  beta : FieldValue s (betaAddr base) G1.beta
  point : pointValue s.mem (s.reg 10#5) = Crypto.BlsG1Double.coordinates p
  curve : onCurve p
  result : (resultRegion s).Valid
  resultAlignment : (s.reg 11#5).toNat % 8 = 0
  resultWrite : ∀ a, (resultRegion s).Contains a → s.mem.canWrite a 1 = true
  stackApart : (fullStack s).Disjoint (resultRegion s)
  codeApart : (wrapperRegion base).Disjoint (resultRegion s)
  link : (s.reg 1#5).toNat % 2 = 0

structure RunOutput (base : Addr) (s t : CPU) (p : G1 Fp) : Prop where
  status : t.reg 10#5 = 0#64
  stack : t.reg 2#5 = s.reg 2#5
  returnPC : t.pc = s.reg 1#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  saved : ∀ slot ∈ frameSlots, t.reg slot.register = s.reg slot.register
  result : t.mem.read64 (s.reg 11#5) = boolWord (G1.inSubgroup p)
  frame : ∀ a, (scopeAt base s).protected a → ¬(fullStack s).Contains a →
    ¬(resultRegion s).Contains a → t.mem.cells a = s.mem.cells a

theorem retire {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m : Machine} {p : G1 Fp}
    (input : RunInput base s env m p) :
    ∃ events n out, MixedRun env tick m s events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ RunOutput base s out p ∧ events.length = callCount ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a) := by
  have align : base.toNat % 2 = 0 := by have := input.aligned; omega
  obtain ⟨m₀,s₀,run₀,context₀,system₀,pc₀,dst₀,gp₀,tp₀,marker,frame₀,access₀⟩ :=
    input.entry.retire (tick := tick) input.pc align
  have infinity₀ := input_ambient_infinity input.entry.memory.stackValid input.entry.memory.point.valid
    input.entry.memory.pointApart input.point marker
  have pcFirst : s₀.pc = base + BitVec.ofNat 64 (scalarSetupOffset false) := pc₀
  have first := scalar_entry false base s₀ pcFirst
  have pointFirst : pointValue (runDecoded (scalarEntry false) s₀).mem
      ((runDecoded (scalarEntry false) s₀).reg 10#5) = Crypto.BlsG1Double.coordinates p := by
    rw [first.memory,show (runDecoded (scalarEntry false) s₀).reg 10#5 = s₀.reg 9#5 from first.point,
      context₀.memory.originalPointPointer,(show StackFrame base s s s₀ from frame₀).point
        input.entry.memory.point.valid input.entry.memory.pointApart]
    exact input.point
  have phaseFirst := input.scalar.phase context₀ input.aligned pcFirst pointFirst input.curve frame₀
  let firstObservations := observations (scalarEntry false) s₀
  obtain ⟨s₁,_,m₁,_,scalarTrace₁,run₁,_,view₁,_,system₁,_,result₁,_,count₁,access₁,_,local₁,_⟩ :=
    retire_scalar_phase_pair (tick := tick + (inputEvents s).length)
      phaseFirst phaseFirst rfl rfl align
  obtain ⟨pc₁,sp₁,gp₁,tp₁,pt₁,dst₁,mark₁⟩ := scalar_phase_returns pcFirst result₁
  have context₁ := context₀.after_scalar run₁ first sp₁ pt₁ local₁ system₁ view₁
  have frame₁ : StackFrame base s s s₁ := (show StackFrame base s s s₀ from frame₀).trans
    (scalar_frame_outside_stack context₀.memory.stackPosition context₀.memory.stackValid first local₁)
  have literal₀ := (show StackFrame base s s s₀ from frame₀).scalar input.scalar.scalar.valid
    input.scalar.scalarApart input.scalarValue
  have literal₁ := frame₁.scalar input.scalar.scalar.valid input.scalar.scalarApart input.scalarValue
  have pcSecond : s₁.pc = base + BitVec.ofNat 64 (scalarSetupOffset true) := pc₁
  have second := scalar_entry true base s₁ pcSecond
  obtain ⟨pointSecond,curveSecond⟩ := scalar_first_output_is_second_input pcFirst input.curve result₁
  rw [scalar_literal_value first literal₀] at pointSecond curveSecond
  have phaseSecond := input.scalar.phase context₁ input.aligned pcSecond pointSecond curveSecond frame₁
  let firstEvents := inputEvents s ++ (firstObservations ++ scalarTrace₁)
  have pre₁ : MixedRun env tick m s firstEvents m₁ s₁ := run₀.append run₁
  obtain ⟨s₂,_,m₂,_,scalarTrace₂,run₂,_,view₂,_,system₂,_,result₂,_,count₂,access₂,_,local₂,_⟩ :=
    retire_scalar_phase_pair (tick := tick + firstEvents.length) phaseSecond phaseSecond rfl rfl align
  obtain ⟨pc₂,sp₂,gp₂,tp₂,pt₂,dst₂,mark₂⟩ := scalar_phase_returns pcSecond result₂
  have context₂ := context₁.after_scalar run₂ second sp₂ pt₂ local₂ system₂ view₂
  have frame₂ : StackFrame base s s s₂ := frame₁.trans
    (scalar_frame_outside_stack context₁.memory.stackPosition context₁.memory.stackValid second local₂)
  obtain ⟨q,qvalue,_,qcompare⟩ := scalar_pair_reference pcFirst literal₁ input.curve result₁ result₂
  have point₂ : pointValue s₂.mem (s₂.reg 9#5) = Crypto.BlsG1Double.coordinates p := by
    rw [context₂.memory.originalPointPointer,frame₂.point input.entry.memory.point.valid input.entry.memory.pointApart]
    exact input.point
  have values := scalar_compare_values pcFirst result₁ result₂ qvalue point₂
    (frame₂.beta input.entry.memory.beta.valid input.entry.memory.betaApart input.beta)
  let preEvents := firstEvents ++ (observations (scalarEntry true) s₁ ++ scalarTrace₂)
  have pre : MixedRun env tick m s preEvents m₂ s₂ := pre₁.append run₂
  have write : (Access.write (s.reg 11#5) .double).permitted s₂.mem = true := by
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨input.resultAlignment,caller_write_of_bytes _ _ _ (fun j hj => ?_)⟩
    have inside : (resultRegion s).Contains (s.reg 11#5 + BitVec.ofNat 64 j) :=
      caller_region_contains_offset (resultRegion s) input.result j hj
    exact (pre.write_byte _ (.inr (.inr inside))).trans (input.resultWrite _ inside)
  let suffix := comparisonEvents base s₂
  obtain ⟨n,out,last,view,system,status,stack,returnPC,gp,tp,saved,answer,frame,access⟩ :=
    retire_comparison (tick := tick + preEvents.length) context₂ pc₂ align values
      (dst₂.trans (dst₁.trans dst₀)) (mark₂.trans (mark₁.trans infinity₀)) input.result input.link write
      input.stackApart input.codeApart
  refine ⟨preEvents ++ suffix,n,out,pre.append last,view,
    system₀.trans (system₁.trans (system₂.trans system)), ?_,?_,?_⟩
  · exact ⟨status,stack,returnPC,gp.trans (gp₂.trans (gp₁.trans gp₀)),
      tp.trans (tp₂.trans (tp₁.trans tp₀)),saved, qcompare ▸ answer,
      fun a held outside result => (frame a held outside result).trans (frame₂ a held outside)⟩
  · simp only [preEvents,firstEvents,firstObservations,suffix,callCount,List.length_append,input_count,
      Crypto.AES128CTR.RISCV64.observations_length,comparison_count,count₁,count₂]
  · intro e member a inside
    rcases List.mem_append.mp member with hs | hs
    · rcases List.mem_append.mp hs with hf | hf
      · rcases List.mem_append.mp hf with h | h
        · exact access₀ e h a inside
        · exact access₁ e h a inside
      · exact access₂ e hf a inside
    · exact access e hs a inside

#print axioms retire

end Crypto.BlsG1InSubgroup.RISCV64
