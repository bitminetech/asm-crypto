import Proofs.KzgComputeCells.RISCVPhases
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

def budget (transform extension : Nat) :=
  32 + 8 + parserBound + 8 + 8 + transform + 8 + extension + 8 + 16

def stepBound : Nat := budget (Crypto.Kzg.EvalToCoeff.RISCV64.stepBound) Crypto.Kzg.ExtendedCells.RISCV64.stepBound

private theorem shortBound (x y : Nat) : 32 + 8 + 16 ≤ budget x y := by unfold budget;omega
private theorem rejectBound (x y : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget x y := by unfold budget;omega

variable {base : Addr} {s t u v : CPU} {size : Nat}
    {c : Invocation base s size} {d : Invocation base t size}

private abbrev traceLength {k : Nat} {es : Trace} {env : Environment base s size} {m : Machine}
    (_ : Checked c env k es m u) := es.length

theorem complete (c : Invocation base s size) (env : Environment base s size) :
    ∃ events out, Done c env (stepBound) events out := by
  obtain ⟨_,_,first⟩ := c.starting env
  by_cases short : size < required
  · obtain ⟨_,_,p,r⟩ := first.tiny short
    obtain ⟨_,_,done⟩ := r.exit p
    exact ⟨_,_,done.weaken (shortBound _ _)⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,_,p,a⟩ := first.parse fit
  obtain ⟨_,_,_,child0⟩ :=
    parse_run a.call a.args env (traceLength p) (env.board.of_system p.system) p.state
  obtain ⟨_,_,q,d⟩ := a.next p child0
  by_cases ok : codeFor s = 0
  · obtain ⟨_,_,r,b⟩ := d.proceed q ok
    obtain ⟨_,_,_,child1⟩ :=
      coeff_run b.call b.args b.canonical env (traceLength r) (env.board.of_system r.system) r.state
    obtain ⟨_,_,t,e⟩ := b.next r child1
    obtain ⟨_,_,_,child2⟩ :=
      extend_run e.call e.args e.canonical env (traceLength t) (env.board.of_system t.system) t.state
    obtain ⟨_,_,w,endRun⟩ := e.next t child2
    exact endRun.exit w
  · obtain ⟨_,_,done⟩ := (d.failed ok).exit q
    exact ⟨_,_,done.weaken (rejectBound _ _)⟩

#print axioms complete

end Crypto.Kzg.ComputeCells.RISCV64
