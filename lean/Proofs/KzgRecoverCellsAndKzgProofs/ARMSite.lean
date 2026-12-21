import Proofs.KzgRecoverCellsAndKzgProofs.ARMAgreement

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

structure Site (ctx : Context) {rom : Region → Prop} {job : Session} {l : Layout}
    {v : Input} {u s : State} (a : Publish.Permit rom job ctx.place l v u s) : Prop where
  route : Delegated ctx.parent (job.area rom)
  enter : ∀ z, Agree ctx (launch ctx.place s) z →
    Session.Admission rom job a.branch v.setup z ∧ Session.Boundary rom job a.branch z
  leave : ∀ z, Agree ctx (launch ctx.place s) z →
    ∀ t, Session.Outcome rom job v.setup z t →
      ∃ r, Agree ctx r t ∧ Rights ctx r ∧ Success.Permit ctx.place u r

structure Resources (ctx : Context) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (u : State) : Prop where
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
  · have lr := congrArg (fun st => st.readReg64 .lr) agree.regs
    simp only [projection_read64] at lr
    exact lr.symm.trans entry.link

#print axioms Site.call
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
