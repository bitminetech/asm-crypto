import Proofs.KzgRecoverCellsAndKzgProofs.ARMPublishInput

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Fk20.ARM64 (Session request)
open Reconstruction (Polynomial)
open Duplicate (Core)
open Arena (VectorAt)
variable {rom : Region → Prop} {job : Session} {b : Bool}
attribute [local irreducible] args launch

structure Permit (rom : Region → Prop) (job : Session) (c : Context) (l : Layout)
    (v : Input) (u s : State) where
  ready : Ready c s
  base : job.base = target c
  requestEq : job.req = request (launch c s)
  branch : Bool
  admission : Session.Admission rom job branch v.setup (launch c s)
  boundary : Session.Boundary rom job branch (launch c s)
  held : Session.Protected rom job
  env : Session.Ambient rom job
  inputs : ∀ i q, (l.source i).Contains q → (job.area rom).shared q
  saved : ∀ q, (stackRegion (stack u).sp 96).Contains q → (job.area rom).shared q

structure Pass {rom : Region → Prop} {job : Session} {c : Context} {l : Layout} {v : Input}
    {u s : State} (a : Permit rom job c l v u s) (xs log : Log) (t : State) : Prop where
  path : Path c s xs (launch c s)
  count : xs.length ≤ 9
  execution : Session.Execution rom job a.branch v.setup (launch c s) a.env log t
  cost : log.length ≤ Session.instructionBound
  access : Session.Allowed rom job log
  result : Session.Outcome rom job v.setup (launch c s) t

theorem Permit.pair (a : Permit rom job c l v u s) (e : Permit rom job c l v w t)
    (d : Polynomial c l v u ys s) (f : Polynomial c l v w ys t) (top : s.sp = t.sp) :
    ∃ xs log j k, Pass a xs log j ∧ Pass e xs log k := by
  obtain ⟨xs,p,q,n⟩ := a.ready.paired e.ready top
  have left := a.ready.atCall d a.base a.requestEq
  have right := e.ready.atCall f e.base e.requestEq
  obtain ⟨j,k,es,r0,r1,len,safe,h,g,_⟩ :=
    Finish.paired left right a.admission e.admission a.boundary e.boundary a.held a.env e.env
  exact ⟨_,_,_,_,⟨p,n,r0,len,safe,h⟩,⟨q,n,r1,len,safe,g⟩⟩

#print axioms Permit.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Publish
