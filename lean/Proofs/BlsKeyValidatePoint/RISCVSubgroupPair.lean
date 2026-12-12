import Proofs.BlsG1InSubgroup.RISCVPaired

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.Baseline (CallAccess)
open Crypto.BlsG1Double (pointValue)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_write_of_bytes)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

attribute [local irreducible] runDecoded observations

theorem RunInput.decodeStart {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m : Machine} {p : G1 Fp} (input : RunInput base s env m p) :
    ∃ n a, MixedRun env tick m s (inputEvents s) n a ∧ SystemRegistersAgree m n ∧ FirstReady base s a env n p ∧
      a.reg 3#5 = s.reg 3#5 ∧ a.reg 4#5 = s.reg 4#5 ∧
      ∀ e ∈ inputEvents s, ∀ access ∈ e, CallAccess (scopeAt base s) (memoryEvent access) := by
  have align : base.toNat % 2 = 0 := by have := input.aligned; omega
  obtain ⟨n,a,run,context,system,pc,dst,gp,tp,marker,frame,owned⟩ := input.entry.retire (tick := tick) input.pc align
  have infinity := input_ambient_infinity input.entry.memory.stackValid input.entry.memory.point.valid
    input.entry.memory.pointApart input.point marker
  have pcFirst : a.pc = base + BitVec.ofNat 64 (scalarSetupOffset false) := pc
  have entered := scalar_entry false base a pcFirst
  have pointFirst : pointValue (runDecoded (scalarEntry false) a).mem
      ((runDecoded (scalarEntry false) a).reg 10#5) = Crypto.BlsG1Double.coordinates p := by
    rw [entered.memory,show (runDecoded (scalarEntry false) a).reg 10#5 = a.reg 9#5 from entered.point,
      context.memory.originalPointPointer,(show StackFrame base s s a from frame).point
        input.entry.memory.point.valid input.entry.memory.pointApart]
    exact input.point
  exact ⟨n,a,run,system,⟨context,input.scalar.phase context input.aligned pcFirst pointFirst input.curve frame,
    infinity,dst,frame⟩,gp,tp,owned⟩

theorem ComparisonReady.decodeRetire {base : Addr} {s a : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n : Machine} {p q : G1 Fp} {events : List (List Access)}
    (input : RunInput base s env m p) (compare : ComparisonReady base s a env n p q)
    (pre : MixedRun env tick m s events n a) :
    ∃ final out, MixedRun env (tick + events.length) n a (comparisonEvents base a) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree n final ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.reg 1#5 ∧
      out.reg 3#5 = a.reg 3#5 ∧ out.reg 4#5 = a.reg 4#5 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = s.reg slot.register) ∧
      out.mem.read64 (s.reg 11#5) = boolWord (G1.inSubgroup p) ∧
      (∀ adr, (scopeAt base s).protected adr → ¬(fullStack s).Contains adr →
        ¬(resultRegion s).Contains adr → out.mem.cells adr = a.mem.cells adr) ∧
      ∀ e ∈ comparisonEvents base a, ∀ access ∈ e, CallAccess (scopeAt base s) (memoryEvent access) := by
  have align : base.toNat % 2 = 0 := by have := input.aligned; omega
  have write : (Access.write (s.reg 11#5) .double).permitted a.mem = true := by
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨input.resultAlignment,caller_write_of_bytes _ _ _ (fun j hj => ?_)⟩
    have inside : (resultRegion s).Contains (s.reg 11#5 + BitVec.ofNat 64 j) :=
      caller_region_contains_offset (resultRegion s) input.result j hj
    exact (pre.write_byte _ (.inr (.inr inside))).trans (input.resultWrite _ inside)
  obtain ⟨final,out,run,view,system,status,stack,link,gp,tp,saved,answer,frame,owned⟩ :=
    retire_comparison (tick := tick + events.length) compare.context compare.pc align compare.values
      compare.destination compare.infinity input.result input.link write input.stackApart input.codeApart
  exact ⟨final,out,run,view,system,status,stack,link,gp,tp,saved,compare.comparison ▸ answer,frame,owned⟩

theorem retire_decode_pair {base : Addr} {s t : CPU}
    {envA : MemorySchedule (scopeAt base s).protected} {envB : MemorySchedule (scopeAt base t).protected}
    {tick : Nat} {m n : Machine} {p q : G1 Fp}
    (a : RunInput base s envA m p) (b : RunInput base t envB n q) (publicState : SamePublic s t) :
    ∃ events finA finB outA outB,
      MixedRun envA tick m s events finA outA ∧ MixedRun envB tick n t events finB outB ∧
      StateAgrees finA outA ∧ StateAgrees finB outB ∧
      SystemRegistersAgree m finA ∧ SystemRegistersAgree n finB ∧
      RunOutput base s outA p ∧ RunOutput base t outB q ∧ events.length = callCount ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (scopeAt base s) (memoryEvent access)) ∧
      (∀ e ∈ events, ∀ access ∈ e, CallAccess (scopeAt base t) (memoryEvent access)) := by
  have align : base.toNat % 2 = 0 := by have := a.aligned; omega
  obtain ⟨m₀,s₀,runA₀,hwA₀,a₀,gpA₀,tpA₀,ownedA₀⟩ := a.decodeStart (tick := tick)
  obtain ⟨n₀,t₀,runB₀,hwB₀,b₀,gpB₀,tpB₀,ownedB₀⟩ := b.decodeStart (tick := tick)
  have rootEvents := input_events_public (a.pc.trans b.pc.symm) publicState.stack publicState.input
  rw [← rootEvents] at runB₀ ownedB₀
  have sameSP₀ : s₀.reg 2#5 = t₀.reg 2#5 := by
    rw [a₀.phase.frame,b₀.phase.frame,publicState.stack]
  have samePoint₀ : s₀.reg 9#5 = t₀.reg 9#5 := by
    rw [a₀.phase.input,b₀.phase.input,publicState.input]
  obtain ⟨s₁,t₁,m₁,n₁,trace₁,runA₁,runB₁,viewA₁,viewB₁,hwA₁,hwB₁,resA₁,resB₁,count₁,ownedA₁,ownedB₁,memA₁,memB₁⟩ :=
    retire_scalar_phase_pair (tick := tick + (inputEvents s).length) a₀.phase b₀.phase sameSP₀ samePoint₀ align
  have a₁ := a₀.advance a runA₁ viewA₁ hwA₁ resA₁ memA₁
  have b₁ := b₀.advance b runB₁ viewB₁ hwB₁ resB₁ memB₁
  let first := inputEvents s ++ (observations (scalarEntry false) s₀ ++ trace₁)
  have preA₁ : MixedRun envA tick m s first m₁ s₁ := runA₀.append runA₁
  have preB₁ : MixedRun envB tick n t first n₁ t₁ := runB₀.append runB₁
  have sameSP₁ : s₁.reg 2#5 = t₁.reg 2#5 := by
    rw [a₁.phase.frame,b₁.phase.frame,publicState.stack]
  have samePoint₁ : s₁.reg 9#5 = t₁.reg 9#5 := by
    rw [a₁.phase.input,b₁.phase.input,publicState.input]
  obtain ⟨s₂,t₂,m₂,n₂,trace₂,runA₂,runB₂,viewA₂,viewB₂,hwA₂,hwB₂,resA₂,resB₂,count₂,ownedA₂,ownedB₂,memA₂,memB₂⟩ :=
    retire_scalar_phase_pair (tick := tick + first.length) a₁.phase b₁.phase sameSP₁ samePoint₁ align
  obtain ⟨_,a₂⟩ := a₁.advance a runA₂ viewA₂ hwA₂ resA₂ memA₂
  obtain ⟨_,b₂⟩ := b₁.advance b runB₂ viewB₂ hwB₂ resB₂ memB₂
  let leading := first ++ (observations (scalarEntry true) s₁ ++ trace₂)
  have preA : MixedRun envA tick m s leading m₂ s₂ := preA₁.append runA₂
  have preB : MixedRun envB tick n t leading n₂ t₂ := preB₁.append runB₂
  obtain ⟨finA,outA,endA,viewA,hwA,statusA,stackA,linkA,gpA,tpA,savedA,answerA,frameA,ownedA⟩ := a₂.decodeRetire a preA
  obtain ⟨finB,outB,endB,viewB,hwB,statusB,stackB,linkB,gpB,tpB,savedB,answerB,frameB,ownedB⟩ := b₂.decodeRetire b preB
  have sameSP₂ : s₂.reg 2#5 = t₂.reg 2#5 := by
    rw [a₂.context.memory.stackPosition,b₂.context.memory.stackPosition,publicState.stack]
  have samePoint₂ : s₂.reg 9#5 = t₂.reg 9#5 := by
    rw [a₂.context.memory.originalPointPointer,b₂.context.memory.originalPointPointer,publicState.input]
  have sameDst₂ : s₂.reg 18#5 = t₂.reg 18#5 := by
    rw [a₂.destination,b₂.destination,publicState.output]
  have suffix := comparison_events_public (base := base) sameSP₂ samePoint₂ sameDst₂
  rw [← suffix] at endB ownedB
  obtain ⟨_,_,gpA₁,tpA₁,_,_,_⟩ := scalar_phase_returns a₀.phase.pc resA₁
  obtain ⟨_,_,gpB₁,tpB₁,_,_,_⟩ := scalar_phase_returns b₀.phase.pc resB₁
  obtain ⟨_,_,gpA₂,tpA₂,_,_,_⟩ := scalar_phase_returns a₁.phase.pc resA₂
  obtain ⟨_,_,gpB₂,tpB₂,_,_,_⟩ := scalar_phase_returns b₁.phase.pc resB₂
  have firstFrameA := scalar_frame_outside_stack a₁.context.memory.stackPosition a₁.context.memory.stackValid
    (scalar_entry true base s₁ a₁.phase.pc) memA₂
  have firstFrameB := scalar_frame_outside_stack b₁.context.memory.stackPosition b₁.context.memory.stackValid
    (scalar_entry true base t₁ b₁.phase.pc) memB₂
  have leftFrame := a₁.frame.trans firstFrameA
  have rightFrame := b₁.frame.trans firstFrameB
  refine ⟨leading ++ comparisonEvents base s₂,finA,finB,outA,outB,preA.append endA,preB.append endB,
    viewA,viewB,hwA₀.trans (hwA₁.trans (hwA₂.trans hwA)),hwB₀.trans (hwB₁.trans (hwB₂.trans hwB)),
    ?_,?_,?_,?_,?_⟩
  · exact ⟨statusA,stackA,linkA,gpA.trans (gpA₂.trans (gpA₁.trans gpA₀)),tpA.trans (tpA₂.trans (tpA₁.trans tpA₀)),
      savedA,answerA, fun p held work result => (frameA p held work result).trans (leftFrame p held work)⟩
  · exact ⟨statusB,stackB,linkB,gpB.trans (gpB₂.trans (gpB₁.trans gpB₀)),tpB.trans (tpB₂.trans (tpB₁.trans tpB₀)),
      savedB,answerB, fun p held work result => (frameB p held work result).trans (rightFrame p held work)⟩
  · simp only [leading,first,callCount,List.length_append,input_count,
      Crypto.AES128CTR.RISCV64.observations_length,comparison_count,count₁,count₂]
  · intro e member access whereSeen
    rcases List.mem_append.mp member with leadingPart | finish
    · rcases List.mem_append.mp leadingPart with one | two
      · rcases List.mem_append.mp one with entry | scalar
        · exact ownedA₀ e entry access whereSeen
        · exact ownedA₁ e scalar access whereSeen
      · exact ownedA₂ e two access whereSeen
    · exact ownedA e finish access whereSeen
  · intro e member access whereSeen
    rcases List.mem_append.mp member with leadingPart | finish
    · rcases List.mem_append.mp leadingPart with one | two
      · rcases List.mem_append.mp one with entry | scalar
        · exact ownedB₀ e entry access whereSeen
        · exact ownedB₁ e scalar access whereSeen
      · exact ownedB₂ e two access whereSeen
    · exact ownedB e finish access whereSeen

#print axioms retire_decode_pair

end Crypto.BlsG1InSubgroup.RISCV64
