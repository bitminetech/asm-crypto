import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSiteClose

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.RISCV64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : CPU}

attribute [local irreducible] launch
open Crypto.BlsXmd.RISCV64 (Plain)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log} {m n k : Machine}
open Success (trail finish)
variable {b : Publish.Permit rom job ctx.place l v w t}
attribute [local irreducible] Session.instructionBound

theorem Site.paired (p : Site ctx a) (q : Site ctx b) (selection : next = some job)
    (left : Owned ctx l v u) (right : Owned ctx l v w)
    (sp : u.reg 2 = w.reg 2)
    (h : Reconstruction.Polynomial ctx.place l v u ys s)
    (g : Reconstruction.Polynomial ctx.place l v w ys t)
    (first : Front d xs (launch ctx.place s) x m)
    (second : Front e xs (launch ctx.place t) y n) :
    ∃ log tail r z, List.length log ≤ Session.instructionBound ∧ List.length tail ≤ 16 ∧
      Complete d rom next l v (xs ++ log ++ tail) r ∧ Complete e rom next l v (xs ++ log ++ tail) z := by
  obtain ⟨one,west,wl⟩ := p.enter x first.same
  obtain ⟨two,east,el⟩ := q.enter y second.same
  obtain ⟨j,k,log,pa,pb,len,safe,ra,rb,_⟩ := Finish.paired
    (p.call h first.same) (q.call g second.same) one two west east wl el
    (invoke d xs.length p.route first.board first.state)
    (invoke e xs.length q.route second.board second.state)
  obtain ⟨ua,sa,ga,la⟩ := p.leave x first.same j ra
  obtain ⟨ub,sb,gb,lb⟩ := q.leave y second.same k rb
  have fa := p.after left h first.same ra sa
  have fb := q.after right g second.same rb sb
  have path := lb.path fb
  rw [← la.trace lb fa fb sp] at path
  obtain ⟨r,L⟩ := p.close selection left first pa safe ra
    ga sa (la.path fa) (la.result fa)
  obtain ⟨z,R⟩ := q.close selection right second pb safe rb
    gb sb path (lb.result fb)
  exact ⟨_,_,r,z,len,Success.length _,L,R⟩

#print axioms Site.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
