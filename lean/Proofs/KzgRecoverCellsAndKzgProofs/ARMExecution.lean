import Proofs.KzgRecoverCellsAndKzgProofs.ARMScheduleFront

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
open Crypto.Kzg.ComputeCells.ARM64 (nested)

def invoke (d : Driver ctx u) (tick : Nat) (route : Delegated ctx.parent (job.area rom)) :
    Session.Ambient rom job := ⟨nested d.env tick route,d.fp⟩

inductive Executed (d : Driver ctx u) (rom : Region → Prop) (next : Option Session) (v : Input) :
    Transform.Log → State → Prop where
  | stop {xs t} (run : Scheduled ctx (Callee ctx) d.env 0 ⟨u,d.fp⟩ xs ⟨t,d.fp⟩) :
      Executed d rom next v xs t
  | publish {job b xs log tail x t y}
      (selection : next = some job)
      (base : job.base = Publish.target ctx.place)
      (route : Delegated ctx.parent (job.area rom))
      (start : Scheduled ctx (Callee ctx) d.env 0 ⟨u,d.fp⟩ xs ⟨x,d.fp⟩)
      (call : Session.Execution rom job b v.setup x (invoke d xs.length route) log t)
      (finish : Scheduled ctx (Callee ctx) d.env (xs.length + log.length) ⟨t,d.fp⟩ tail ⟨y,d.fp⟩) :
      Executed d rom next v (xs ++ log ++ tail) y

structure Complete (d : Driver ctx u) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (xs : Transform.Log) (t : State) : Prop where
  path : Executed d rom next v xs t
  safe : Safe ctx xs
  fixed : Stable u t
  post : Rows.Rejected l v u t ∨ Success.Result l v u t

theorem Front.reject (r : Front d xs s x) (owned : Owned ctx l v u)
    (h : Rows.Rejected l v u s) : Complete d rom next l v xs x :=
  ⟨.stop r.path,r.safe,r.fixed,.inl (r.same.reject owned h)⟩

theorem safeChild (route : Delegated ctx.parent (job.area rom)) (h : Session.Allowed rom job log) :
    Safe ctx log :=
  fun e he => route.widen (h e he)

theorem stableChild (h : Session.Outcome rom job v.setup x t) :
    Stable x t := Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed.frame h.platform (by decide)

#print axioms Front.reject
#print axioms safeChild
#print axioms stableChild
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
