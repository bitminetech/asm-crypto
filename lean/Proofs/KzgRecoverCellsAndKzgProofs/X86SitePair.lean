import Proofs.KzgRecoverCellsAndKzgProofs.X86SiteClose

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {ctx : Context} {child : Extension ctx} {s t u w z : Cpu} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.X86_64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X86_64 (byteView)
open Crypto.Baseline (KeepsBorrowed)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : Cpu}

attribute [local irreducible] launch
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsClearCofactor.X86_64 (Permits)
variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log}
open Success (trail finish)
variable {b : Publish.Permit rom job ctx.place l v w t}
attribute [local irreducible] Session.instructionBound

theorem Site.paired (p : Site ctx a) (q : Site ctx b) (selection : next = some job)
    (left : Owned ctx l v u) (right : Owned ctx l v w)
    (auth : ScopedAuthority ctx.parent ctx.place.auth) (sp : u.regs.get .rsp = w.regs.get .rsp)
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
  have la := p.leave x first.same j ra
  have lb := q.leave y second.same k rb
  have fa := p.after h first.same ra
  have fb := q.after g second.same rb
  have path := lb.path fb
  rw [← la.trace lb fa fb sp] at path
  obtain ⟨r,L⟩ := p.close selection left first pa safe ra
    (r := j) ⟨auth⟩ ⟨rfl,fun _ _ => rfl⟩ (la.path fa) (la.result fa)
  obtain ⟨z,R⟩ := q.close selection right second pb safe rb
    (r := k) ⟨auth⟩ ⟨rfl,fun _ _ => rfl⟩ path (lb.result fb)
  exact ⟨_,_,r,z,len,Success.length _,L,R⟩

#print axioms Site.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
