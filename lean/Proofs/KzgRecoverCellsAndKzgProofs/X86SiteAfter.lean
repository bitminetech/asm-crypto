import Proofs.KzgRecoverCellsAndKzgProofs.X86Site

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

theorem Site.after (p : Site ctx a) (d : Reconstruction.Polynomial ctx.place l v u ys s)
    (agree : Agree ctx (launch ctx.place s) x)
    (result : Session.Outcome rom job v.setup x t) :
    Publish.After ctx.place l v u t := by
  have room := d.data.table.room
  have fit := room.space.room
  have table := d.data.change (a.ready.frame d) (by intro e;cases e)
  have preserved := (table.table.outside.unpublished room.space).2.2
  have fixed : Rows.Kept u s (launch ctx.place s) :=
    ((a.ready.frame d).locals room).sub (Entrance.split fit).savedLocal
  have slots := d.slots.keep fit fixed
  obtain ⟨site,answer⟩ := (p.call d agree).answer result
  have sp : x.regs.get .rsp = (launch ctx.place s).regs.get .rsp := congrArg (fun z => z.regs.get .rsp) agree.regs
  have kept (q : Address) (hit : (job.area rom).shared q) :
      (byteView t.mem).cells q = (byteView (launch ctx.place s).mem).cells q :=
    (result.frame q hit).trans (agree.cell q (p.route.shared q hit))
  refine ⟨site,answer,?_,
    slots.keep fit (fun q hit => kept q (a.saved q hit)),?_,result.live,?_⟩
  · exact fun i q hit => (kept q (a.inputs i q hit)).trans (preserved i q hit)
  · rw [result.stack,sp,a.ready.fields.1,BitVec.sub_add_cancel,d.sp]
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    exact Crypto.BlsPairingCheck.keep_word (fun q hit =>
      (kept q (a.link q hit)).trans
        (table.table.outside q (fun bad => Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.above fit q ⟨bad,hit⟩)
          (fun bad => a.space.work q ⟨bad,hit⟩))) a.space.valid

#print axioms Site.after
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
