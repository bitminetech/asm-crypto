import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScheduleFront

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
open Crypto.Kzg.ComputeCells.RISCV64 (nested restrict_event)
open Crypto.BlsClearCofactor.RISCV64 (Retirement)

def invoke (d : Driver ctx u) (tick : Nat) (route : Delegated ctx.parent (job.area rom))
    (board : ScalarBoard m) (state : StateAgrees m x) : Session.Runtime rom job x where
  ambient := ⟨nested d.env.schedule tick route,fun i => d.env.event (tick + i),
    fun i a => restrict_event route (d.env.permitted (tick + i) a),
    fun p h => d.env.ram p (route.protects p h)⟩
  machine := m
  board := board
  initial := state

def ChildRun (job : Session) (rom : Region → Prop) (b : Bool) (v : Input)
    (x : CPU) (env : Session.Runtime rom job x) (log : Transform.Log) (last : Machine) (out : CPU) :=
  ∃ es fs z j, log = es ++ fs ∧ Session.Started rom job b v.setup x env es j z ∧
    Session.FinalPath env.ambient es.length j z fs last out ∧
    Retirement env.ambient.schedule 0 env.machine x log last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last

inductive Executed (d : Driver ctx u) (rom : Region → Prop) (next : Option Session) (v : Input) :
    Transform.Log → CPU → Prop where
  | stop {xs t n} (run : Scheduled ctx (Callee ctx) d.env 0 d.machine u (nativeEvents xs) n t)
      (state : StateAgrees n t) (system : SystemRegistersAgree d.machine n) :
      Executed d rom next v xs t
  | publish {job b xs log tail x t y m n k}
      (selection : next = some job)
      (base : job.base = Publish.target ctx.place)
      (route : Delegated ctx.parent (job.area rom))
      (start : Scheduled ctx (Callee ctx) d.env 0 d.machine u (nativeEvents xs) m x)
      (board : ScalarBoard m) (state : StateAgrees m x)
      (call : ChildRun job rom b v x (invoke d xs.length route board state) log n t)
      (finish : Scheduled ctx (Callee ctx) d.env (xs.length + log.length) n t (nativeEvents tail) k y)
      (last : StateAgrees k y) (system : SystemRegistersAgree d.machine k) :
      Executed d rom next v (xs ++ log ++ tail) y

structure Complete (d : Driver ctx u) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (xs : Transform.Log) (t : CPU) : Prop where
  path : Executed d rom next v xs t
  safe : Safe ctx xs
  fixed : Stable u t
  post : Rows.Rejected l v u t ∨ Success.Result l v u t

theorem Front.reject (r : Front d xs s x m) (owned : Owned ctx l v u)
    (h : Rows.Rejected l v u s) : Complete d rom next l v xs x :=
  ⟨.stop r.path r.state r.system,r.safe,r.fixed,.inl (r.same.reject owned h)⟩

theorem safeChild (route : Delegated ctx.parent (job.area rom)) (h : Session.Allowed rom job log) :
    Safe ctx log :=
  nativeRights (fun e he a ha => route.widen (h e he a ha))

theorem stableChild (h : Session.Outcome rom job v.setup x t) :
    Stable x t := ⟨h.platform 3 (.inl rfl),h.platform 4 (.inr rfl)⟩

#print axioms Front.reject
#print axioms safeChild
#print axioms stableChild
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
