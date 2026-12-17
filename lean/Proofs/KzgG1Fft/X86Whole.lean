import Proofs.KzgG1Fft.X86ReversePair

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


namespace Joint
variable (j : Joint) (a : Session.Family j.session)

def bound := reversalCost j.session.req.k + a.budget + 44

theorem execute (cs : a.Callees) (img : ∀ b, ReversalImage (j.ctx b))
    (targets : ∀ b, CanonicalCalls (j.ctx b))
    (embedReverse : ∀ b {s es t}, ReversePath (j.ctx b) s es t → a.path b s es t) :
    ∃ T es, a.model.path j.session.entry es T ∧ es.length ≤ j.bound a ∧
      ∀ b, Result (j.ctx b) (T b) := by
  let U : States := fun b => atReversal (j.ctx b)
  have d (b : Bool) : Dispatched (j.ctx b) (U b) := (j.opened b).dispatch (targets b)
  have pre := prefix_public j.same (j.ready false) (j.ready true) (j.alive false) (j.alive true)
    (j.opened false) (j.opened true)
  have p := a.route (S := j.session.entry) (T := U) (events := fun b => prefixEvents (j.ctx b))
    (fun b => j.parent b (d b).path) pre.1
  obtain ⟨u,v,es,left,right,le,h,k⟩ := reverse_pair j.same (d false) (d true) (img false) (img true)
  let V : States := fun b => if b then v else u
  have q : a.model.path U es V := by
    intro b
    apply embedReverse b
    cases b
    · exact left
    · exact right
  have start : ∀ b, StageEntry (j.ctx b) (V b) := by
    intro b
    cases b
    · exact h
    · exact k
  obtain ⟨T,fs,r,size,out⟩ := j.transform a cs start
  refine ⟨T,_,a.model.append (a.model.append p q) r,?_,out⟩
  unfold bound
  rw [List.length_append,List.length_append,j.req_eq false]
  change (prefixEvents (j.ctx false)).length + es.length + fs.length ≤ _
  omega

#print axioms execute
end Joint

end Crypto.Kzg.G1Fft.X86_64
