import Proofs.KzgRecoverCellsAndKzgProofs.X86Agreement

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

structure Site (ctx : Context) {rom : Region → Prop} {job : Session} {l : Layout}
    {v : Input} {u s : Cpu} (a : Publish.Permit rom job ctx.place l v u s) : Prop where
  route : Delegated ctx.parent (job.area rom)
  valid : (⟨(launch ctx.place s).regs.get .rsp,8⟩ : Region).Valid
  link : ∀ q, (⟨(launch ctx.place s).regs.get .rsp,8⟩ : Region).Contains q → ctx.parent.protected q
  enter : ∀ z, Agree ctx (launch ctx.place s) z →
    Session.Admission rom job a.branch v.setup z ∧ Session.Boundary rom job a.branch z
  leave : ∀ z, Agree ctx (launch ctx.place s) z →
    ∀ t, Session.Outcome rom job v.setup z t →
      Success.Permit ctx.place u t

structure Resources (ctx : Context) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (u : Cpu) : Prop where
  access : ∀ {hist ys s}, Reconstruction.Reach ctx.place l v u hist (some ys) s →
    ∃ job, next = some job ∧ ∃ a : Publish.Permit rom job ctx.place l v u s, Site ctx a

theorem Site.call (p : Site ctx a) (d : Reconstruction.Polynomial ctx.place l v u ys s)
    (agree : Agree ctx (launch ctx.place s) x) :
    Finish.AtCall l v ctx.place.base job x := by
  have entry := a.ready.atCall d a.base a.requestEq
  have fix : Fk20.Fixed (l.child v) (byteView (launch ctx.place s).mem) (byteView x.mem) := by
    intro q hit
    rw [← entry.request] at hit
    exact agree.cell q (p.route.shared q (.inl hit))
  refine ⟨entry.ready,entry.cells,entry.base,entry.request,?_,?_⟩
  · have eq := fix.coefficients (d.data.table.room.space.valid.fk20 entry.ready.space).1
    exact eq.symm ▸ entry.coeff
  · have sp : x.regs.get .rsp = (launch ctx.place s).regs.get .rsp := congrArg (fun z => z.regs.get .rsp) agree.regs
    refine Eq.trans ?_ entry.link
    rw [sp,Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    exact Crypto.BlsPairingCheck.keep_word (fun q hit => agree.cell q (p.link q hit)) p.valid

#print axioms Site.call
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
