import Proofs.BlsG1InSubgroup.RISCVPairStages

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.AES128CTR.RISCV64 (observations)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

attribute [local irreducible] observations

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  returnPC : s.reg 1#5 = t.reg 1#5

theorem retire_pair {base : Addr} {s t : CPU}
    {envA : MemorySchedule (scopeAt base s).protected} {envB : MemorySchedule (scopeAt base t).protected}
    {tick : Nat} {m n : Machine} {p q : G1 Fp}
    (a : RunInput base s envA m p) (b : RunInput base t envB n q) (publicState : SamePublic s t) :
    ∃ events finA finB outA outB,
      MixedRun envA tick m s events finA outA ∧ MixedRun envB tick n t events finB outB ∧
      StateAgrees finA outA ∧ StateAgrees finB outB ∧
      SystemRegistersAgree m finA ∧ SystemRegistersAgree n finB := by
  have align : base.toNat % 2 = 0 := by have := a.aligned; omega
  obtain ⟨m₀,s₀,runA₀,hwA₀,a₀⟩ := a.start (tick := tick)
  obtain ⟨n₀,t₀,runB₀,hwB₀,b₀⟩ := b.start (tick := tick)
  have rootEvents := input_events_public (a.pc.trans b.pc.symm) publicState.stack publicState.input
  rw [← rootEvents] at runB₀
  have sameSP₀ : s₀.reg 2#5 = t₀.reg 2#5 := by
    rw [a₀.phase.frame,b₀.phase.frame,publicState.stack]
  have samePoint₀ : s₀.reg 9#5 = t₀.reg 9#5 := by
    rw [a₀.phase.input,b₀.phase.input,publicState.input]
  obtain ⟨s₁,t₁,m₁,n₁,trace₁,runA₁,runB₁,viewA₁,viewB₁,hwA₁,hwB₁,resA₁,resB₁,_,_,_,memA₁,memB₁⟩ :=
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
  obtain ⟨s₂,t₂,m₂,n₂,trace₂,runA₂,runB₂,viewA₂,viewB₂,hwA₂,hwB₂,resA₂,resB₂,_,_,_,memA₂,memB₂⟩ :=
    retire_scalar_phase_pair (tick := tick + first.length) a₁.phase b₁.phase sameSP₁ samePoint₁ align
  obtain ⟨_,a₂⟩ := a₁.advance a runA₂ viewA₂ hwA₂ resA₂ memA₂
  obtain ⟨_,b₂⟩ := b₁.advance b runB₂ viewB₂ hwB₂ resB₂ memB₂
  let leading := first ++ (observations (scalarEntry true) s₁ ++ trace₂)
  have preA : MixedRun envA tick m s leading m₂ s₂ := preA₁.append runA₂
  have preB : MixedRun envB tick n t leading n₂ t₂ := preB₁.append runB₂
  obtain ⟨finA,outA,endA,viewA,hwA⟩ := a₂.retire a preA
  obtain ⟨finB,outB,endB,viewB,hwB⟩ := b₂.retire b preB
  have sameSP₂ : s₂.reg 2#5 = t₂.reg 2#5 := by
    rw [a₂.context.memory.stackPosition,b₂.context.memory.stackPosition,publicState.stack]
  have samePoint₂ : s₂.reg 9#5 = t₂.reg 9#5 := by
    rw [a₂.context.memory.originalPointPointer,b₂.context.memory.originalPointPointer,publicState.input]
  have sameDst₂ : s₂.reg 18#5 = t₂.reg 18#5 := by
    rw [a₂.destination,b₂.destination,publicState.output]
  have suffix := comparison_events_public (base := base) sameSP₂ samePoint₂ sameDst₂
  rw [← suffix] at endB
  exact ⟨leading ++ comparisonEvents base s₂,finA,finB,outA,outB,preA.append endA,preB.append endB,
    viewA,viewB,hwA₀.trans (hwA₁.trans (hwA₂.trans hwA)),hwB₀.trans (hwB₁.trans (hwB₂.trans hwB))⟩

#print axioms retire_pair

end Crypto.BlsG1InSubgroup.RISCV64
