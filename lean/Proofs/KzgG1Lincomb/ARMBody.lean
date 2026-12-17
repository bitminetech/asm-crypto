import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMSteps
import Proofs.KzgG1Lincomb.ARMEnter
import Proofs.KzgG1Lincomb.ARMRead


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z


omit z in
def bodyCost (a : Family w) : Nat := Loop.budget w.req.n * (a.cost+256) + 1

theorem body (permit : w.Permission) (svc : a.Callees)
    (h : ∀ b, w.Here b (S b) 76)
    (scalar : ∀ b, (S b).readReg64 .x1 = w.req.scalars) :
    ∃ T, a.Travel S T a.bodyCost ∧ ∀ b, w.Here b (T b) 536 ∧
      (T b).readReg64 .x0 = 0#64 ∧ w.req.Result (view (w.entry b)) (view (T b)) 0#64 := by
  have start : a.model.holds S .start := fun b => ⟨h b,scalar b,empty _⟩
  obtain ⟨U,⟨e,path,le⟩,done,val⟩ := Loop.execute (a.prepare z permit svc) (a.steps z permit svc) start
  have bound : a.Travel S U (Loop.budget w.req.n * (a.cost+256)) := ⟨e,path,le⟩
  obtain ⟨T,r,t⟩ := a.doSuccess z (S := U) (fun b => (done b).toHere)
  refine ⟨T,bound.join r,?_⟩
  intro b
  refine ⟨(t b).toHere,(t b).first,Request.success w.layout.large ?_⟩
  rw [z.same b]
  unfold view
  rw [(t b).memory]
  exact val b

#print axioms body

end Family
end Session
end Crypto.Kzg.G1Lincomb.ARM64
