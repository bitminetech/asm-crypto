import Proofs.KzgRecoverCellsAndKzgProofs.ARMExecution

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
variable {r : State}

theorem Site.close (p : Site ctx a) (selection : next = some job) (owned : Owned ctx l v u)
    (head : Front d xs (launch ctx.place s) x)
    (call : Session.Execution rom job a.branch v.setup x
      (invoke d xs.length p.route) log t)
    (safe : Session.Allowed rom job log) (outcome : Session.Outcome rom job v.setup x t)
    (rights : Rights ctx r) (same : Agree ctx r t)
    (path : Blocks.Path ctx.place r tr (finish r))
    (result : Success.Result l v u (finish r)) :
    ∃ out, Complete d rom next l v (xs ++ log ++ tr) out := by
  have tail := Flow.wrapper (child := Callee ctx) rights path
  have body := safeChild (ctx := ctx) p.route safe
  have before := head.fixed.chain (stableChild (v := v) outcome)
  obtain ⟨out,walk,regs,mem⟩ := tail.run d.env d.fp (xs.length + log.length) t same.regs same.mem
  have rev : Agree ctx t r := ⟨same.regs.symm,fun q h => (same.mem q h).symm⟩
  have post : Agree ctx (finish r) out := ⟨regs,mem⟩
  exact ⟨out,.publish selection a.base p.route head.path call walk,
    (head.safe.append body).append tail.access,
    ((before.chain rev.stable).chain tail.fixed).chain post.stable,.inr (post.success owned result)⟩

#print axioms Site.close
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
