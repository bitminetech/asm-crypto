import Proofs.KzgRecoverCellsAndKzgProofs.RISCVExecution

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
variable {r : CPU}

theorem Site.close (p : Site ctx a) (selection : next = some job) (owned : Owned ctx l v u)
    (head : Front d xs (launch ctx.place s) x m)
    (call : Session.Execution rom job a.branch v.setup x
      (invoke d xs.length p.route head.board head.state) log t)
    (safe : Session.Allowed rom job log) (outcome : Session.Outcome rom job v.setup x t)
    (rights : Rights ctx r) (same : Agree ctx r t)
    (path : Blocks.Path ctx.place r tr (finish r))
    (result : Success.Result l v u (finish r)) :
    ∃ out, Complete d rom next l v (xs ++ log ++ tr) out := by
  have tail := Flow.wrapper (child := Callee ctx) rights path
  have body := safeChild (ctx := ctx) p.route safe
  have before := head.fixed.chain (stableChild (v := v) outcome)
  obtain ⟨es,fs,z,j,last,eq,started,final,retire,state,sys⟩ := call
  have live : Live ctx.parent last r t :=
    ⟨head.board.of_system sys,state,⟨same.pc,same.regs,same.mem⟩⟩
  obtain ⟨k,out,walk⟩ := tail.visit d.env (xs.length + log.length) live
  have rev : Agree ctx t r := ⟨same.regs.symm,same.pc.symm,fun q h => (same.mem q h).symm⟩
  have post : Agree ctx (finish r) out :=
    ⟨walk.live.agree.registers,walk.live.agree.pc,walk.live.agree.memory⟩
  refine ⟨out,.publish (b := a.branch) selection a.base p.route head.path head.board head.state
    ⟨es,fs,z,j,eq,started,final,retire,state,sys⟩ walk.path walk.live.state
    (head.system.trans (sys.trans walk.system)),?_,?_,.inr (post.success owned result)⟩
  · exact (head.safe.append body).append walk.access
  · exact ((before.chain rev.stable).chain walk.fixed).chain post.stable

#print axioms Site.close
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
