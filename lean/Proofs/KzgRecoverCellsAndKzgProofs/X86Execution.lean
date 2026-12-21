import Proofs.KzgRecoverCellsAndKzgProofs.X86ScheduleFront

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
open Crypto.Kzg.ComputeCells.X86_64 (nested)

def invoke (d : Driver ctx u) (tick : Nat) (route : Delegated ctx.parent (job.area rom)) :
    Session.Ambient rom job := ⟨nested d.env tick route⟩

inductive Executed (d : Driver ctx u) (rom : Region → Prop) (next : Option Session) (v : Input) :
    Transform.Log → Cpu → Prop where
  | stop {xs t} (run : Scheduled ctx (Callee ctx) d.env 0 u xs t) :
      Executed d rom next v xs t
  | publish {job b xs log tail x t y}
      (selection : next = some job)
      (base : job.base = Publish.target ctx.place)
      (route : Delegated ctx.parent (job.area rom))
      (start : Scheduled ctx (Callee ctx) d.env 0 u xs x)
      (call : Session.Execution rom job b v.setup x (invoke d xs.length route) log t)
      (finish : Scheduled ctx (Callee ctx) d.env (xs.length + log.length) t tail y) :
      Executed d rom next v (xs ++ log ++ tail) y

structure Complete (d : Driver ctx u) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (xs : Transform.Log) (t : Cpu) : Prop where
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
    Stable x t := h.platform

#print axioms Front.reject
#print axioms safeChild
#print axioms stableChild
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
