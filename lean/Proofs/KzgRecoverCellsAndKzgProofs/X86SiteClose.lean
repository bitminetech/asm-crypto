import Proofs.KzgRecoverCellsAndKzgProofs.X86Execution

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
variable {r : Cpu}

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
  obtain ⟨out,walk,mem⟩ := tail.run d.env (xs.length + log.length) t.mem same.mem
  have eq : {r with mem := t.mem} = t := same.regs.symm
  rw [eq] at walk
  have rev : Stable t r := Eq.symm same.stable
  have post : Agree ctx (finish r) {(finish r) with mem := out} := ⟨rfl,mem⟩
  exact ⟨_,.publish selection a.base p.route head.path call walk,
    (head.safe.append body).append tail.access,
    ((before.chain rev).chain tail.fixed).chain post.stable,.inr (post.success owned result)⟩

#print axioms Site.close
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
