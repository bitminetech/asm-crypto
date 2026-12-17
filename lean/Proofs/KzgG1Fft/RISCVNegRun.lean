import Proofs.KzgG1Fft.RISCVNegEntry

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Poly1305.RISCV64 (loaded)

namespace Session.Neg
variable {w : Session} {s t : CPU} {b : Bool} {c : Cursor}
variable {addr : Address} {es fs : Events}
variable {i j : Crypto.BlsG1Neg.RISCV64Actual.Invocation addr}

def cost : Nat := 240

def trace (i : Crypto.BlsG1Neg.RISCV64Actual.Invocation addr) (a u d : Events) := a ++ u ++ d

def Route (i : Crypto.BlsG1Neg.RISCV64Actual.Invocation addr) (es : Events) (t : CPU) :=
  ∃ a u d, Crypto.BlsG1Neg.RISCV64Actual.Executed i a u d ∧ es = trace i a u d ∧ t = Crypto.BlsG1Neg.RISCV64Actual.complete i.cpu

structure Serial (i : Crypto.BlsG1Neg.RISCV64Actual.Invocation addr) (es : Events) (t : CPU) : Prop where
  path : Route i es t
  kept : Kept i.cpu t
  value : Crypto.BlsG1Neg.Result (readPoint (view i.cpu) (source i.cpu)) (readPoint (view t) (destination i.cpu))
  outside : ∀ p, ¬(frameRegion i.cpu).Contains p → ¬(wholePoint (destination i.cpu)).Contains p →
    (view t).cells p = (view i.cpu).cells p

theorem Route.length (h : Route i es t) : es.length ≤ cost := by
  obtain ⟨a,u,d,path,rfl,rfl⟩ := h
  exact path.bound

theorem Route.public (h : Route i es s) (g : Route j fs t) (same : Crypto.BlsG1Neg.RISCV64Actual.SamePublic i j) : es = fs := by
  obtain ⟨_,_,_,p,rfl,_⟩ := h
  obtain ⟨_,_,_,q,rfl,_⟩ := g
  exact Crypto.BlsG1Neg.RISCV64Actual.same_trace p q same

theorem retained (r : Crypto.BlsG1Neg.RISCV64Actual.Result i t) : Kept i.cpu t :=
  ⟨True.intro,r.returns,r.stack,
    r.saved 2,r.saved 3,r.saved 4,r.saved 6,r.saved 7,r.saved 8,r.saved 9,r.saved 10⟩

theorem value (r : Crypto.BlsG1Neg.RISCV64Actual.Result i t) :
    Crypto.BlsG1Neg.Result (readPoint (view i.cpu) (source i.cpu)) (readPoint (view t) (destination i.cpu)) := by
  rw [← point,← point]
  exact r.reference

theorem run (i : Crypto.BlsG1Neg.RISCV64Actual.Invocation addr) : ∃ t es, Serial i es t := by
  obtain ⟨a,u,d,p⟩ := native_path i
  have result : Crypto.BlsG1Neg.RISCV64Actual.Result i (Crypto.BlsG1Neg.RISCV64Actual.complete i.cpu) := native_result i
  refine ⟨_,_,⟨a,u,d,p,rfl,rfl⟩,retained result,value result,?_⟩
  intro q hf ho
  exact i.serialFrame (fun h => h.elim ho hf)

#print axioms run
#print axioms Route.public
end Session.Neg

end Crypto.Kzg.G1Fft.RISCV64
