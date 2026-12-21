import Proofs.KzgVerifyBlobKzgProofBatch.X86PairFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pairing
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open Crypto.BlsPairingCheck.X86_64 (AffineData GroupData FinalData OneData CodeFixed)
open X86
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)

structure Grants (ctx : Context) (r : Region) (out : Address) (s : Cpu) : Prop where
  profile : hasADX = ctx.adx
  reads : ∀ p, Crypto.BlsPairingCheck.borrowed (layout r out) (Crypto.BlsPairingCheck.X86_64.stack s).full p → CanRead ctx.auth p
  writes : ∀ p, Crypto.BlsPairingCheck.written (layout r out) (Crypto.BlsPairingCheck.X86_64.stack s).full p → CanWrite ctx.auth p
  stackAligned : (Crypto.BlsPairingCheck.X86_64.stack s).child.toNat % 16 = 8
  placed : Crypto.BlsPairingCheck.X86_64.Placed s s ctx.auth
  code : CodeFixed (layout r out) s
  targets : ∀ site : Crypto.BlsPairingCheck.X86_64.Site, canonical (s.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Crypto.BlsPairingCheck.X86_64.Site, canonical (site.linkValue s.rip) = true
  affine : AffineData s ctx.auth (layout r out)
  group : GroupData s ctx.auth (layout r out)
  final : FinalData s ctx.auth (layout r out)
  one : OneData s ctx.auth (layout r out)
  exitData : Crypto.BlsPairingCheck.X86_64.ExitData s ctx.auth

theorem Grants.resources (g : Grants ctx (l.scratch v) l.valid s)
    (eq : s.regs.get .rsp = (frame caller).child)
    (space : Caller.Space l v (frame caller)) : Resources ctx (l.scratch v) l.valid s := by
  obtain ⟨fits,inside,_⟩ := Initialize.pairStack space.room eq
  have access : Differences.Space (l.scratch v) l.valid (Crypto.BlsPairingCheck.X86_64.stack s).full
      (fun p => CanRead ctx.auth p) (fun p => CanWrite ctx.auth p) :=
    ⟨space.valid.out,space.valid.outAligned,space.valid.disjoint,Crypto.BlsMillerLoop.Stack.valid fits,
     fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩,
     fun q hit => space.out q ⟨inside q hit.1,hit.2⟩,g.reads,g.writes⟩
  exact ⟨g.profile,access,g.stackAligned,g.placed,g.code,g.targets,g.links,g.affine,g.group,g.final,g.one,fits,g.exitData⟩

structure AccessPlan (ctx : Context) (l : Caller.Layout) (v : Input) (s : Cpu) : Prop where
  front : PacketFront.Access ctx .check s
  body : Grants ctx (l.scratch v) l.valid (PacketFront.entry ctx .check s)

def AccessPlan.setup (g : AccessPlan ctx l v s)
    (d : Tail.Packet l v caller s) (space : Caller.Space l v (frame caller))
    (pos : s.rip = ctx.base + 2250#64) (live : s.ms = none) :
    Setup ctx (l.scratch v) l.settings l.valid s := by
  let h := g.front.front d space pos live
  have eq : h.cpu.regs.get .rsp = (frame caller).child := by
    exact h.stack.trans (congrArg (· - 8#64) d.stack)
  exact ⟨h,g.body.resources eq space⟩

#print axioms Grants.resources
#print axioms AccessPlan.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pairing
