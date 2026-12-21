import Proofs.KzgRecoverCellsAndKzgProofs.ARMSiteClose

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {ctx : Context} {child : Extension ctx} {s t u w z : State} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.ARM64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : State}

attribute [local irreducible] launch
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Crypto.Baseline (CallAccess)
variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log}
open Success (trail finish)
variable {b : Publish.Permit rom job ctx.place l v w t}
attribute [local irreducible] Session.instructionBound

theorem Site.paired (p : Site ctx a) (q : Site ctx b) (selection : next = some job)
    (left : Owned ctx l v u) (right : Owned ctx l v w)
    (sp : u.sp = w.sp) (link : u.readReg64 .lr = w.readReg64 .lr)
    (h : Reconstruction.Polynomial ctx.place l v u ys s)
    (g : Reconstruction.Polynomial ctx.place l v w ys t)
    (first : Front d xs (launch ctx.place s) x)
    (second : Front e xs (launch ctx.place t) y) :
    ∃ log tail r z, List.length log ≤ Session.instructionBound ∧ List.length tail ≤ 16 ∧
      Complete d rom next l v (xs ++ log ++ tail) r ∧ Complete e rom next l v (xs ++ log ++ tail) z := by
  obtain ⟨one,west⟩ := p.enter x first.same
  obtain ⟨two,east⟩ := q.enter y second.same
  obtain ⟨j,k,log,pa,pb,len,safe,ra,rb,_⟩ := Finish.paired
    (p.call h first.same) (q.call g second.same) one two west east a.held
    (invoke d xs.length p.route)
    (invoke e xs.length q.route)
  obtain ⟨ua,sa,ga,la⟩ := p.leave x first.same j ra
  obtain ⟨ub,sb,gb,lb⟩ := q.leave y second.same k rb
  have fa := p.after left h first.same ra sa
  have fb := q.after right g second.same rb sb
  have path := lb.path fb
  rw [← la.trace lb fa fb sp link] at path
  obtain ⟨r,L⟩ := p.close selection left first pa safe ra
    ga sa (la.path fa) (la.result fa)
  obtain ⟨z,R⟩ := q.close selection right second pb safe rb
    gb sb path (lb.result fb)
  exact ⟨_,_,r,z,len,Success.length _,L,R⟩

#print axioms Site.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
