import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearAccess
import Proofs.KzgVerifyBlobKzgProofBatch.CallerLinear

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

theorem Start.effect (h : Start ctx j (l.scratch v) v.blobs.size s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) :
    Caller.Effect l v (frame caller) s.mem (entry ctx j s).mem := by
  obtain ⟨_,_,_,_,ram,_⟩ := LinearArgs.run j ctx.base s h.profile h.pc
    h.image h.live h.read h.write h.after
  rw [entry,ram,h.layout.fill_eq]
  exact space.fillHeader valid

theorem Site.stack (h : Site ctx rom j (l.scratch v) v.blobs.size s) (d : Records.Current l v caller s) :
    h.cpu.sp = (frame caller).child := by
  rw [h.state.2.2.1,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem Run.effect (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller))
    (valid : (l.buffers v).Valid v) :
    Caller.Effect l v (frame caller) s.mem u.mem := by
  cases h with
  | mk site inputs path =>
    have e := site.start.effect space valid
    rw [← site.atCall] at e
    apply e.trans
    apply Caller.confined _ space
    intro q miss
    have no : ¬site.resources.rights.exclusive q := by
      intro yes
      have hit := site.resources.confined q yes
      rw [site.stack d] at hit
      exact miss hit
    exact path.outside q no

theorem Run.live (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u) : u.status = .Running := by
  cases h with
  | mk site inputs path => exact path.returned.live

#print axioms Run.live

#print axioms Start.effect
#print axioms Site.stack
#print axioms Run.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
