import Proofs.KzgComputeCellsAndKzgProofs.RISCVPhases
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

def budget (transform extension : Nat) :=
  32 + 8 + parserBound + 8 + 8 + transform + 8 + extension + 8 + 16

def stepBound : Nat := budget (Crypto.Kzg.EvalToCoeff.RISCV64.stepBound) Crypto.Kzg.Fk20.RISCV64.Session.instructionBound

private theorem shortBound (x y : Nat) : 32 + 8 + 16 ≤ budget x y := by unfold budget;omega
private theorem rejectBound (x y : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget x y := by unfold budget;omega

variable {base : Addr} {s t u v : CPU} {size : Nat}
    {c : Invocation rom base s size} {d : Invocation rom base t size}

private abbrev traceLength {k : Nat} {es : Trace} {env : Environment rom base s size} {m : Machine}
    (_ : Checked c env k es m u) := es.length

theorem complete (c : Invocation rom base s size) (lib : Library c st) (env : Environment rom base s size) :
    ∃ events out, Done st c env (stepBound) events out := by
  obtain ⟨_,_,first⟩ := c.starting env
  by_cases short : size < required
  · obtain ⟨_,_,p,r⟩ := first.tiny (st := st) short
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
      (e.gate lib).run env (traceLength t) (env.board.of_system t.system) t.state
    obtain ⟨_,_,w,endRun⟩ := e.next t lib child2
    exact endRun.exit w
  · obtain ⟨_,_,done⟩ := (d.failed (st := st) ok).exit q
    exact ⟨_,_,done.weaken (rejectBound _ _)⟩

#print axioms complete

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
