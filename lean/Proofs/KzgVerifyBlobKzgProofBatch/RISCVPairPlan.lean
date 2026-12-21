import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPairFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)


open Crypto.BlsPairingCheck.RISCV64 (AffineData GroupData FinalData OneData CodeFixed)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure Grants (ctx : Context) (r : Region) (out : Address) (s : CPU) : Prop where
  reads : ∀ p, Crypto.BlsPairingCheck.borrowed (layout r out) (Crypto.BlsPairingCheck.RISCV64.stack s).full p → s.mem.canRead p 1 = true
  writes : ∀ p, Crypto.BlsPairingCheck.written (layout r out) (Crypto.BlsPairingCheck.RISCV64.stack s).full p → s.mem.canWrite p 1 = true
  stackAligned : (Crypto.BlsPairingCheck.RISCV64.stack s).child.toNat % 16 = 0
  placed : Crypto.BlsPairingCheck.RISCV64.Placed s s
  code : CodeFixed (layout r out) s
  perm : ScopedPermissions ctx.parent s.mem
  links : ∀ site : Crypto.BlsPairingCheck.RISCV64.Site, (site.linkValue s.pc).toNat % 2 = 0
  affine : AffineData s ctx.parent (layout r out)
  group : GroupData s ctx.parent (layout r out)
  final : FinalData s ctx.parent (layout r out)
  one : OneData s ctx.parent (layout r out)
  exitData : Crypto.BlsPairingCheck.RISCV64.ExitData s

theorem Grants.resources (g : Grants ctx (l.scratch v) l.valid s)
    (eq : s.reg 2 = (frame caller).child + 48#64)
    (space : Caller.Space l v (frame caller)) : Resources ctx (l.scratch v) l.valid s := by
  obtain ⟨fits,inside,_⟩ := Initialize.pairStack space.room eq
  have access : Differences.Space (l.scratch v) l.valid (Crypto.BlsPairingCheck.RISCV64.stack s).full
      (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) :=
    ⟨space.valid.out,space.valid.outAligned,space.valid.disjoint,Crypto.BlsMillerLoop.Stack.valid fits,
     fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩,
     fun q hit => space.out q ⟨inside q hit.1,hit.2⟩,g.reads,g.writes⟩
  exact ⟨access,g.stackAligned,g.placed,g.code,g.perm,g.links,g.affine,g.group,g.final,g.one,fits,g.exitData⟩

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  front : PacketFront.Access ctx .check s
  body : Grants ctx (l.scratch v) l.valid (PacketFront.entry ctx .check s)

def AccessPlan.setup (g : AccessPlan ctx l v s)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.pc = ctx.base + 1220#64) :
    Setup ctx (l.scratch v) l.settings l.valid s := by
  let h := g.front.front d pos
  have eq : h.cpu.reg 2 = (frame caller).child + 48#64 := by
    have sp : h.cpu.reg 2 = s.reg 2 + 48#64 := h.stack
    rw [sp,d.stack]
    simp [Crypto.BlsMillerLoop.Stack.child,frame]
  exact ⟨h,g.body.resources eq space⟩

#print axioms Grants.resources
#print axioms AccessPlan.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing
