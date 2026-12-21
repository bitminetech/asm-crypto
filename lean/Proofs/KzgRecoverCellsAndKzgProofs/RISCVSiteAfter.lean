import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSite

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

theorem Site.after (p : Site ctx a) (owned : Owned ctx l v u)
    (d : Reconstruction.Polynomial ctx.place l v u ys s)
    (agree : Agree ctx (launch ctx.place s) x)
    (result : Session.Outcome rom job v.setup x t) (last : Agree ctx y t) :
    Publish.After ctx.place l v u y := by
  have room := d.data.table.room
  have fit := room.space.room
  have table := d.data.change (a.ready.frame d) (by intro e;cases e)
  have preserved := (table.table.outside.unpublished room.space).2.2
  have fixed : Rows.Kept u s (launch ctx.place s) :=
    ((a.ready.frame d).locals room).sub (Entrance.split fit).savedLocal
  have slots := d.slots.keep fit fixed
  obtain ⟨site,answer⟩ := (p.call d agree).answer result
  have sp : x.reg 2 = (launch ctx.place s).reg 2 := by simp only [CPU.reg,agree.regs]
  have rev : Agree ctx t y := ⟨last.regs.symm,last.pc.symm,fun q hit => (last.mem q hit).symm⟩
  have kept (q : Address) (hit : (job.area rom).shared q) :
      y.mem.cells q = (launch ctx.place s).mem.cells q :=
    (rev.cell q (p.route.shared q hit)).trans ((result.frame q hit).trans (agree.cell q (p.route.shared q hit)))
  refine ⟨last.pc.trans site,rev.answer owned answer,?_,
    slots.keep fit (fun q hit => kept q (a.saved q hit)),?_⟩
  · exact fun i q hit => (kept q (a.inputs i q hit)).trans (preserved i q hit)
  · have top : y.reg 2 = t.reg 2 := by simp only [CPU.reg,last.regs]
    exact top.trans (result.stack.trans (sp.trans (a.ready.fields.1.trans d.sp)))

#print axioms Site.after
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
