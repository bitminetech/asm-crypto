import Proofs.KzgComputeCells.X86Phases
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def budget (transform extension : Nat) :=
  32 + 8 + parserBound + 8 + 8 + transform + 8 + extension + 8 + 16

def stepBound (profile : Profile) : Nat := budget (Crypto.Kzg.EvalToCoeff.X86_64.stepBound profile.coeff) Crypto.Kzg.ExtendedCells.X86_64.stepBound

private theorem shortBound (x y : Nat) : 32 + 8 + 16 ≤ budget x y := by unfold budget;omega
private theorem rejectBound (x y : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget x y := by unfold budget;omega

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size : Nat}
    {c : Invocation profile base s size} {d : Invocation profile base t size}

private abbrev traceLength {k : Nat} {es : Trace} {env : Environment c}
    (_ : Checked c env k es u) := es.length

theorem complete (c : Invocation profile base s size) (env : Environment c) :
    ∃ events out, Done c env (stepBound profile) events out := by
  obtain ⟨_,first⟩ := c.starting env
  by_cases short : size < required
  · obtain ⟨_,p,r⟩ := first.tiny short
    obtain ⟨_,_,done⟩ := r.exit p
    exact ⟨_,_,done.weaken (shortBound _ _)⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,p,a⟩ := first.parse fit
  obtain ⟨_,_,child0⟩ :=
    parse_run a.call a.args env (traceLength p)
  obtain ⟨_,q,d⟩ := a.next p child0
  by_cases ok : codeFor s = 0
  · obtain ⟨_,r,b⟩ := d.proceed q ok
    obtain ⟨_,_,child1⟩ :=
      coeff_run b.call b.args b.canonical env (traceLength r)
    obtain ⟨_,t,e⟩ := b.next r child1
    obtain ⟨_,_,child2⟩ :=
      extend_run e.call e.args e.canonical env (traceLength t)
    obtain ⟨_,w,endRun⟩ := e.next t child2
    exact endRun.exit w
  · obtain ⟨_,_,done⟩ := (d.failed ok).exit q
    exact ⟨_,_,done.weaken (rejectBound _ _)⟩

#print axioms complete

end Crypto.Kzg.ComputeCells.X86_64
