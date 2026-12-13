import Proofs.BlsPsi2.X86ADXSchedule
import Proofs.BlsFp2MulFp.X86Equal

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXObservations : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)

private def Allowed (borrow : BorrowScope) (events : List Event) : Prop :=
  ∀ e ∈ events, CallAccess borrow (ReportedAccess e.1 e.2.1 e.2.2)

private theorem Allowed.append {scope : BorrowScope} {a b : List Event}
    (first : Allowed scope a) (last : Allowed scope b) : Allowed scope (a++b) := by
  intro e h
  exact (List.mem_append.mp h).elim (first e) (last e)

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput negOutput normalInput returnedInput finalCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem full_accesses {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {affineEvents scaleEvents : List Event} {route}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority (affineCall c).cpu affineEvents a)
    (o : Outer c a r scaleEvents route) :
    ∀ e ∈ fullTrace base c.cpu a affineEvents scaleEvents route.events,
      CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have start : Allowed (scope base c.cpu) _ := (through_affine_setup c).borrowed_accesses c.permissions
  have affine : Allowed (scope base c.cpu) _ := path.rights (affine_under_parent c)
  have scPrep : Allowed (scope base c.cpu) _ := o.scalePrep.borrowed_accesses c.permissions
  have scale : Allowed (scope base c.cpu) _ := o.scale.borrowed_accesses (scale_under_parent r)
  have x : Allowed (scope base c.cpu) _ := o.selectX.borrowed_accesses c.permissions
  have np : Allowed (scope base c.cpu) _ := o.negPrep.borrowed_accesses c.permissions
  have ne : Allowed (scope base c.cpu) _ := o.neg.path.rights c.permissions
  have y : Allowed (scope base c.cpu) _ := o.selectY.borrowed_accesses c.permissions
  have norm : Allowed (scope base c.cpu) _ := o.normal.path.borrowed_accesses c.permissions
  have ret : Allowed (scope base c.cpu) _ := (outer_serial o).1.borrowed_accesses c.permissions
  change Allowed _ (fullTrace base c.cpu a affineEvents scaleEvents route.events)
  unfold fullTrace
  exact ((((start.append affine).append (scPrep.append scale)).append ((x.append np).append ne)).append
    ((y.append norm).append ret))

def instructionBound : Nat :=
  Crypto.BlsG2Affine.X86_64.instructionBound + Scale.stepCount scaleAccelerated + 434

private theorem local_count (ops : List Instr) (s : Cpu) : (localTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [localTrace,List.length_cons,ih]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem full_bound {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {affineEvents scaleEvents : List Event} {route}
    (o : Outer c a r scaleEvents route) (h : affineEvents.length ≤ Crypto.BlsG2Affine.X86_64.instructionBound) :
    (fullTrace base c.cpu a affineEvents scaleEvents route.events).length ≤ instructionBound := by
  simp only [fullTrace,List.length_append,affineTrace,maskedTrace,headTrace,scaleTrace,selectedTrace,negateTrace,
    normalTailTrace,local_count,(scale_trace_length o.scaleTrace),o.neg.detail.count]
  have scan (p q : Val) : (scanSchedule p q 12).length = 24 := rfl
  have pick (p q r : Val) : (selectionSchedule p q r 12).length = 120 := rfl
  have one (p q r : Val) : (normalSchedule p q r 6).length = 18 := rfl
  have zero (p q : Val) : (clearSchedule p q 6).length = 12 := rfl
  have mask (p : Val) : (maskEvents p).length = 3 := rfl
  simp only [scan,pick,one,zero,mask]
  change 11+24+3+2+1+affineEvents.length+(3+1+Scale.stepCount scaleAccelerated)+
    (3+120+(2+1)+97)+(3+120+(2+18+2+12+1)+8) ≤ _
  unfold instructionBound
  omega

end Crypto.BlsPsi2.X86_64.ADX
