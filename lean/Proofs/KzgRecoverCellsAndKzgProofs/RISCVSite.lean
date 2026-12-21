import Proofs.KzgRecoverCellsAndKzgProofs.RISCVAgreement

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

structure Site (ctx : Context) {rom : Region → Prop} {job : Session} {l : Layout}
    {v : Input} {u s : CPU} (a : Publish.Permit rom job ctx.place l v u s) : Prop where
  route : Delegated ctx.parent (job.area rom)
  enter : ∀ z, Agree ctx (launch ctx.place s) z →
    Session.Admission rom job a.branch v.setup z ∧ Session.Boundary rom job a.branch z ∧
      Session.Protected rom job z
  leave : ∀ z, Agree ctx (launch ctx.place s) z →
    ∀ t, Session.Outcome rom job v.setup z t →
      ∃ r, Agree ctx r t ∧ Rights ctx r ∧ Success.Permit ctx.place u r

structure Resources (ctx : Context) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (u : CPU) : Prop where
  access : ∀ {hist ys s}, Reconstruction.Reach ctx.place l v u hist (some ys) s →
    ∃ job, next = some job ∧ ∃ a : Publish.Permit rom job ctx.place l v u s, Site ctx a

theorem Site.call (p : Site ctx a) (d : Reconstruction.Polynomial ctx.place l v u ys s)
    (agree : Agree ctx (launch ctx.place s) x) :
    Finish.AtCall l v ctx.place.base job x := by
  have entry := a.ready.atCall d a.base a.requestEq
  have fix : Fk20.Fixed (l.child v) (launch ctx.place s).mem x.mem := by
    intro q hit
    rw [← entry.request] at hit
    exact agree.cell q (p.route.shared q (.inl hit))
  refine ⟨entry.ready,entry.cells,entry.base,entry.request,?_,?_⟩
  · have eq := fix.coefficients (d.data.table.room.space.valid.fk20 entry.ready.space).1
    exact eq.symm ▸ entry.coeff
  · have lr : x.reg 1 = (launch ctx.place s).reg 1 := by simp only [CPU.reg,agree.regs]
    exact lr.trans entry.link

#print axioms Site.call
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
