import Proofs.BlsG1InSubgroup.X86ComparePhase

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 16000

def finiteGate {adx : Bool} {base : Val} (c : Invocation adx base) : Bool :=
  !(multipliedPoint (initialPoint c)).isInfinity

def matchedGate {adx : Bool} {base : Val} (c : Invocation adx base) : Bool :=
  xGate (initialPoint c) (multipliedPoint (initialPoint c))

def productCount : Nat := Probe.productZ.code.length + productMarkers.length

def xCount : Nat := compareCode.length + compareMarkers.length

def comparisonCount (adx : Bool) : Nat :=
  scalarPrefixCount adx + productCount + 5 * (4 + mulCount adx) + xCount +
    4 * (4 + mulCount adx) + (4 + addCount)

theorem field_start_pair {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) {s t : Cpu} {events : List Event}
    (runA : LinkedReplay (linkedFamily adx base) a.clipped a.cpu events s)
    (runB : LinkedReplay (linkedFamily adx base) b.clipped b.cpu events t)
    (sa : ScalarPrefixResult a s) (sb : ScalarPrefixResult b t)
    (count : events.length = scalarPrefixCount adx)
    (betaA : fieldValue (byteView a.cpu.mem) (betaRegion base).base = fromFp G1.beta)
    (betaB : fieldValue (byteView b.cpu.mem) (betaRegion base).base = fromFp G1.beta) :
    PairFieldState a b (finiteGate a) (finiteGate b) 180 0 (productStage s) (productStage t)
      (events ++ productEvents s) (scalarPrefixCount adx + productCount) := by
  obtain ⟨outA,pcA,readyA,inputsA⟩ := product_replay a runA sa ctx.imageA betaA
  obtain ⟨outB,pcB,readyB,inputsB⟩ := product_replay b runB sb ctx.imageB betaB
  have same := product_public (sa.pc.trans sb.pc.symm) (by rw [sa.stack,sb.stack,ctx.stack]) sa.live sb.live
  rw [← same] at outB
  exact ⟨runA.append outA,runB.append outB,readyA,readyB,pcA,pcB,inputsA,inputsB,by simp [productEvents,productCount,count]⟩

theorem x_field_block {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) {s t : Cpu} {events : List Event} {steps : Nat}
    (start : PairFieldState a b (finiteGate a) (finiteGate b) 180 0 s t events steps) :
    ∃ x y shared, PairFieldState a b (finiteGate a) (finiteGate b) 301 5 x y shared (steps + 5 * (4 + mulCount adx)) := by
  obtain ⟨_,_,_,after0⟩ := field_step_pair ctx 0 start (next := 203) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after1⟩ := field_step_pair ctx 1 after0 (next := 224) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after2⟩ := field_step_pair ctx 2 after1 (next := 247) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after3⟩ := field_step_pair ctx 3 after2 (next := 276) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after4⟩ := field_step_pair ctx 4 after3 (next := 301) (by cases adx <;> decide +kernel)
  have count : steps + fieldCount adx 0 + fieldCount adx 1 + fieldCount adx 2 +
      fieldCount adx 3 + fieldCount adx 4 = steps + 5 * (4 + mulCount adx) := by
    simp [fieldCount]
    omega
  exact ⟨_,_,_,count ▸ after4⟩

theorem x_transition_pair {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) {s t : Cpu} {events : List Event} {steps : Nat}
    (start : PairFieldState a b (finiteGate a) (finiteGate b) 301 5 s t events steps) :
    PairFieldState a b (matchedGate a) (matchedGate b) 430 5 (xStage s) (xStage t)
      (events ++ xEvents s) (steps + xCount) := by
  obtain ⟨outA,pa,readyA,va⟩ := x_replay start.left start.first start.pcA ctx.imageA start.valuesA
  obtain ⟨outB,pb,readyB,vb⟩ := x_replay start.right start.second start.pcB ctx.imageB start.valuesB
  have same := x_public (start.pcA.trans start.pcB.symm)
    (by rw [start.first.stack,start.second.stack,ctx.stack]) start.first.live start.second.live
  rw [← same] at outB
  exact ⟨start.left.append outA,start.right.append outB,readyA,readyB,pa,pb,va,vb,by simp [xEvents,xCount,start.count]⟩

theorem y_field_block {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) {s t : Cpu} {events : List Event} {steps : Nat}
    (start : PairFieldState a b (matchedGate a) (matchedGate b) 430 5 s t events steps) :
    ∃ x y shared, PairFieldState a b (matchedGate a) (matchedGate b) 561 10 x y shared (steps + 4 * (4 + mulCount adx) + (4 + addCount)) := by
  obtain ⟨_,_,_,after5⟩ := field_step_pair ctx 5 start (next := 456) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after6⟩ := field_step_pair ctx 6 after5 (next := 481) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after7⟩ := field_step_pair ctx 7 after6 (next := 506) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after8⟩ := field_step_pair ctx 8 after7 (next := 532) (by cases adx <;> decide +kernel)
  obtain ⟨_,_,_,after9⟩ := field_step_pair ctx 9 after8 (next := 561) (by cases adx <;> decide +kernel)
  have count : steps + fieldCount adx 5 + fieldCount adx 6 + fieldCount adx 7 +
      fieldCount adx 8 + fieldCount adx 9 = steps + 4 * (4 + mulCount adx) + (4 + addCount) := by
    simp [fieldCount]
    omega
  exact ⟨_,_,_,count ▸ after9⟩

theorem comparison_fields_pair {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) {s t : Cpu} {events : List Event}
    (ra : LinkedReplay (linkedFamily adx base) a.clipped a.cpu events s)
    (rb : LinkedReplay (linkedFamily adx base) b.clipped b.cpu events t)
    (sa : ScalarPrefixResult a s) (sb : ScalarPrefixResult b t)
    (count : events.length = scalarPrefixCount adx)
    (betaA : fieldValue (byteView a.cpu.mem) (betaRegion base).base = fromFp G1.beta)
    (betaB : fieldValue (byteView b.cpu.mem) (betaRegion base).base = fromFp G1.beta) :
    ∃ x y shared, PairFieldState a b (matchedGate a) (matchedGate b) 561 10 x y shared (comparisonCount adx) := by
  let start := field_start_pair ctx ra rb sa sb count betaA betaB
  obtain ⟨_,_,_,x⟩ := x_field_block ctx start
  exact y_field_block ctx (x_transition_pair ctx x)

#print axioms comparison_fields_pair

end Crypto.BlsG1InSubgroup.X86_64
