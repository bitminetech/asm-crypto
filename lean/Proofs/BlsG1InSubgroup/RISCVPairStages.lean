import Proofs.BlsG1InSubgroup.RISCVRun

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsG1Mul.Standard.RISCV64 (AmbientResult entryStack)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_write_of_bytes)
open EthLib.Cryptography.Bls (blsX Fp G1)

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

attribute [local irreducible] runDecoded

structure FirstReady (base : Addr) (s a : CPU)
    (env : MemorySchedule (scopeAt base s).protected) (m : Machine) (p : G1 Fp) : Prop where
  context : FieldContext base s a env m
  phase : ScalarPhaseInput base false s a a env m p
  infinity : a.reg 19#5 = boolWord p.isInfinity
  destination : a.reg 18#5 = s.reg 11#5
  frame : StackFrame base s s a

theorem RunInput.start {base : Addr} {s : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m : Machine} {p : G1 Fp} (input : RunInput base s env m p) :
    ∃ n a, MixedRun env tick m s (inputEvents s) n a ∧ SystemRegistersAgree m n ∧ FirstReady base s a env n p := by
  have align : base.toNat % 2 = 0 := by have := input.aligned; omega
  obtain ⟨n,a,run,context,system,pc,dst,_,_,marker,frame,_⟩ := input.entry.retire (tick := tick) input.pc align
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
  exact ⟨n,a,run,system,context,input.scalar.phase context input.aligned pcFirst pointFirst input.curve frame,
    infinity,dst,frame⟩

structure SecondReady (base : Addr) (s first a : CPU)
    (env : MemorySchedule (scopeAt base s).protected) (m : Machine) (p : G1 Fp) : Prop where
  context : FieldContext base s a env m
  phase : ScalarPhaseInput base true s a a env m (Crypto.BlsG1Mul.reference blsX p)
  firstPC : first.pc = base + BitVec.ofNat 64 (scalarSetupOffset false)
  firstResult : AmbientResult (runDecoded (scalarEntry false) first) a p
  infinity : a.reg 19#5 = boolWord p.isInfinity
  destination : a.reg 18#5 = s.reg 11#5
  frame : StackFrame base s s a

theorem FirstReady.advance {base : Addr} {s a b : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n₀ n₁ : Machine} {p : G1 Fp} {events : List (List Access)}
    (input : RunInput base s env m p) (start : FirstReady base s a env n₀ p)
    (run : MixedRun env tick n₀ a events n₁ b)
    (view : StateAgrees n₁ b) (system : SystemRegistersAgree n₀ n₁)
    (result : AmbientResult (runDecoded (scalarEntry false) a) b p)
    (localFrame : ∀ adr, (scopeAt base s).protected adr → ¬(entryStack (runDecoded (scalarEntry false) a)).Contains adr →
      ¬(pointRegion ((runDecoded (scalarEntry false) a).reg 12#5)).Contains adr → b.mem.cells adr = a.mem.cells adr) :
    SecondReady base s a b env n₁ p := by
  have first := scalar_entry false base a start.phase.pc
  obtain ⟨pc,sp,_,_,pt,dst,mark⟩ := scalar_phase_returns start.phase.pc result
  have context := start.context.after_scalar run first sp pt localFrame system view
  have frame := start.frame.trans (scalar_frame_outside_stack start.context.memory.stackPosition
    start.context.memory.stackValid first localFrame)
  have literal := start.frame.scalar input.scalar.scalar.valid input.scalar.scalarApart input.scalarValue
  obtain ⟨point,curve⟩ := scalar_first_output_is_second_input start.phase.pc input.curve result
  rw [scalar_literal_value first literal] at point curve
  exact ⟨context,input.scalar.phase context input.aligned pc point curve frame,start.phase.pc,result,
    mark.trans start.infinity,dst.trans start.destination,frame⟩

structure ComparisonReady (base : Addr) (s a : CPU)
    (env : MemorySchedule (scopeAt base s).protected) (m : Machine) (p q : G1 Fp) : Prop where
  context : FieldContext base s a env m
  pc : a.pc = base + 92#64
  values : ArithmeticValues base a (coordinates p.x p.y p.z) G1.beta (pointScratch q.x q.y q.z)
  infinity : a.reg 19#5 = boolWord p.isInfinity
  destination : a.reg 18#5 = s.reg 11#5
  comparison : comparison p q = G1.inSubgroup p

theorem SecondReady.advance {base : Addr} {s first a b : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n₀ n₁ : Machine} {p : G1 Fp} {events : List (List Access)}
    (input : RunInput base s env m p) (start : SecondReady base s first a env n₀ p)
    (run : MixedRun env tick n₀ a events n₁ b)
    (view : StateAgrees n₁ b) (system : SystemRegistersAgree n₀ n₁)
    (result : AmbientResult (runDecoded (scalarEntry true) a) b (Crypto.BlsG1Mul.reference blsX p))
    (localFrame : ∀ adr, (scopeAt base s).protected adr → ¬(entryStack (runDecoded (scalarEntry true) a)).Contains adr →
      ¬(pointRegion ((runDecoded (scalarEntry true) a).reg 12#5)).Contains adr → b.mem.cells adr = a.mem.cells adr) :
    ∃ q, ComparisonReady base s b env n₁ p q := by
  have second := scalar_entry true base a start.phase.pc
  obtain ⟨pc,sp,_,_,pt,dst,mark⟩ := scalar_phase_returns start.phase.pc result
  have context := start.context.after_scalar run second sp pt localFrame system view
  have frame := start.frame.trans (scalar_frame_outside_stack start.context.memory.stackPosition
    start.context.memory.stackValid second localFrame)
  have literal := start.frame.scalar input.scalar.scalar.valid input.scalar.scalarApart input.scalarValue
  obtain ⟨q,value,_,subgroup⟩ := scalar_pair_reference start.firstPC literal input.curve start.firstResult result
  have point : pointValue b.mem (b.reg 9#5) = Crypto.BlsG1Double.coordinates p := by
    rw [context.memory.originalPointPointer,frame.point input.entry.memory.point.valid input.entry.memory.pointApart]
    exact input.point
  have values := scalar_compare_values start.firstPC start.firstResult result value point
    (frame.beta input.entry.memory.beta.valid input.entry.memory.betaApart input.beta)
  exact ⟨q,context,pc,values,mark.trans start.infinity,dst.trans start.destination,subgroup⟩

theorem ComparisonReady.retire {base : Addr} {s a : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n : Machine} {p q : G1 Fp} {events : List (List Access)}
    (input : RunInput base s env m p) (compare : ComparisonReady base s a env n p q)
    (pre : MixedRun env tick m s events n a) :
    ∃ final out, MixedRun env (tick + events.length) n a (comparisonEvents base a) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree n final := by
  have align : base.toNat % 2 = 0 := by have := input.aligned; omega
  have write : (Access.write (s.reg 11#5) .double).permitted a.mem = true := by
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨input.resultAlignment,caller_write_of_bytes _ _ _ (fun j hj => ?_)⟩
    have inside : (resultRegion s).Contains (s.reg 11#5 + BitVec.ofNat 64 j) :=
      caller_region_contains_offset (resultRegion s) input.result j hj
    exact (pre.write_byte _ (.inr (.inr inside))).trans (input.resultWrite _ inside)
  obtain ⟨final,out,run,view,system,_⟩ :=
    retire_comparison (tick := tick + events.length) compare.context compare.pc align compare.values
      compare.destination compare.infinity input.result input.link write input.stackApart input.codeApart
  exact ⟨final,out,run,view,system⟩

#print axioms RunInput.start
#print axioms FirstReady.advance
#print axioms SecondReady.advance
#print axioms ComparisonReady.retire

end Crypto.BlsG1InSubgroup.RISCV64
