import Proofs.BlsPsi2.RISCVSerial
import Proofs.BlsFp2MulFpStandard.RISCVEqual

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)

private def Allowed (borrow : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ x ∈ e, CallAccess borrow (memoryEvent x)

private theorem Allowed.append {scope : BorrowScope} {a b : List (List Access)}
    (first : Allowed scope a) (last : Allowed scope b) : Allowed scope (a ++ b) := by
  intro e h x hx
  exact (List.mem_append.mp h).elim (fun h => first e h x hx) (fun h => last e h x hx)

attribute [local irreducible] affineCPU scaleCPU selectedCPU normalizedCPU negInput negOutput normalizedInput in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem full_accesses {base : Addr} {c : Invocation base} {a u : CPU} {events}
    (path : AffineNative (affineCall c) (affineCPU c.cpu) events a)
    (l : AffineResult (affineCall c) a) (o : Outer c a u) :
    ∀ e ∈ fullTrace c.cpu a u events, ∀ x ∈ e, CallAccess (scope base c.cpu) (memoryEvent x) := by
  have head : Allowed (scope base c.cpu) (affineTrace c.cpu) :=
    (through_affine_setup c).borrowed_accesses (Context.initial c).authority
  have af : Allowed (scope base c.cpu) events := path.borrowed
  have scPrep : Allowed (scope base c.cpu) (scaleTrace a) :=
    o.scalePrep.borrowed_accesses (affine_context path l).authority
  have sc : Allowed (scope base c.cpu) (scaleEvents a) := o.scale.circuit.borrowed_accesses o.scaleEntry.ctx.authority
  have x : Allowed (scope base c.cpu) (selectedTrace false u) := o.selectX.borrowed_accesses o.chooseX.ctx.authority
  have np : Allowed (scope base c.cpu) (negateTrace (selectedCPU false u)) :=
    o.negPrep.borrowed_accesses (o.chooseX.ctx.advance o.selectX).authority
  have ne : Allowed (scope base c.cpu) (negEvents u) := o.neg.run.borrowed_accesses o.negEntry.ctx.authority
  have y : Allowed (scope base c.cpu) (selectedTrace true (negOutput u)) := o.selectY.borrowed_accesses o.chooseY.ctx.authority
  have n : Allowed (scope base c.cpu) (normalizationTrace (normalizedInput u)) :=
    o.normal.borrowed_accesses o.beforeNormal.ctx.authority
  have f : Allowed (scope base c.cpu) _ := o.finish.borrowed_accesses (o.beforeNormal.ctx.advance o.normal).authority
  change Allowed _ (fullTrace c.cpu a u events)
  unfold fullTrace
  exact ((((head.append af).append (scPrep.append sc)).append ((x.append np).append ne)).append ((y.append n).append f))

def instructionBound : Nat :=
  Crypto.BlsG2Affine.RISCV64.instructionBound + Crypto.BlsFp2MulFpStandard.RISCV64.stepCount + 602

private theorem neg_count (s : CPU) : (Crypto.BlsFp2NegStandard.RISCV64.observation s).length = 175 := by
  simp only [Crypto.BlsFp2NegStandard.RISCV64.observation,List.length_append,observations_length]
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 14000 in
theorem full_bound (s a u : CPU) (events : List (List Access))
    (h : events.length ≤ Crypto.BlsG2Affine.RISCV64.instructionBound) :
    (fullTrace s a u events).length ≤ instructionBound := by
  simp only [fullTrace,List.length_append,affineTrace,headTrace,scaleTrace,selectedTrace,
    negateTrace,negEvents,normalizationTrace,scaleEvents,observations_length,List.length_append,
    Crypto.BlsFp2MulFpStandard.RISCV64.trace_size,neg_count]
  have scan (p q : Addr) : (scanSchedule p q 12).length = 60 := rfl
  have pick (p q r : Addr) : (selectionSchedule p q r 12).length = 120 := rfl
  have one (p q r : Addr) : (normalSchedule p q r 6).length = 42 := rfl
  have zero (p q : Addr) : (zeroSchedule p q 6).length = 24 := rfl
  simp only [scan,pick,one,zero]
  change 14+4+60+2+2+1+events.length+(4+1+Crypto.BlsFp2MulFpStandard.RISCV64.stepCount)+
      (4+120+(2+1)+175)+(4+120+(5+42+2+24)+15) ≤ _
  unfold instructionBound
  omega

end Crypto.BlsPsi2.RISCV64
