import Proofs.BlsPairingCheck.X86Serial
import Proofs.KzgVerifyBlobKzgProofBatch.PacketAccess
import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketBuild

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pairing
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs NativePacket Sums)
open Crypto.BlsPairingCheck.X86_64 (buffers Begin Inputs SamePublic Outcome instructionBound)
open Crypto.Kzg.BatchImages.Workspace (slot)

open Crypto.BlsPairingCheck.X86_64 (AffineData GroupData FinalData OneData CodeFixed)
open X86
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

structure Resources (ctx : Context) (r : Region) (out : Address) (s : Cpu) : Prop where
  profile : hasADX = ctx.adx
  access : Differences.Space r out (Crypto.BlsPairingCheck.X86_64.stack s).full (CanRead ctx.auth) (CanWrite ctx.auth)
  stackAligned : (Crypto.BlsPairingCheck.X86_64.stack s).child.toNat % 16 = 8
  placed : Crypto.BlsPairingCheck.X86_64.Placed s s ctx.auth
  code : CodeFixed (layout r out) s
  targets : ∀ site : Crypto.BlsPairingCheck.X86_64.Site, canonical (s.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Crypto.BlsPairingCheck.X86_64.Site, canonical (site.linkValue s.rip) = true
  affine : AffineData s ctx.auth (layout r out)
  group : GroupData s ctx.auth (layout r out)
  final : FinalData s ctx.auth (layout r out)
  one : OneData s ctx.auth (layout r out)
  fits : (Crypto.BlsPairingCheck.X86_64.stack s).fits
  exitData : Crypto.BlsPairingCheck.X86_64.ExitData s ctx.auth

structure Setup (ctx : Context) (r : Region) (cfg out : Address) (s : Cpu)
    extends PacketFront.Front ctx r cfg out .check s where
  resources : Resources ctx r out cpu

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address} {s t : Cpu} {a : Batch}

theorem Setup.preserved (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) (byteView s.mem) v.setup a) :
    NativePacket (pairs r) (byteView h.cpu.mem) v.setup a := before.move ready h.keeps

theorem Setup.buffers_eq (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) (byteView s.mem) v.setup a) : buffers h.cpu = layout r out := by
  obtain ⟨_,_,_,p,w,o,_⟩ := h.enter
  have count := (h.preserved ready before).count
  unfold buffers
  rw [p,w,o]
  change BlsPairingCheck.Layout.mk _ _ _ ((byteView h.cpu.mem).read64 (pairs r)).toNat = _
  rw [count]
  rfl

theorem Setup.begin (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) (byteView s.mem) v.setup a) :
    Begin h.cpu ctx.auth := by
  have g := h.resources
  refine ⟨?_,g.placed,g.fits,g.stackAligned,?_,h.enter.2.2.2.2.2.2.2,g.targets,g.links,g.exitData⟩
  · rw [h.buffers_eq ready before]
    exact g.access.access ready
  · rw [h.buffers_eq ready before]
    exact g.code

theorem Setup.inputs (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) (byteView s.mem) v.setup a) :
    Inputs h.cpu ctx.auth (buffers h.cpu) (packet (pairs r) (byteView s.mem)) := by
  have g := h.resources
  have ok := h.preserved ready before
  rw [h.buffers_eq ready before,before.same ok]
  exact ⟨⟨ok.inputs (out := out),g.affine,g.group⟩,g.final,g.one⟩

#print axioms Setup.preserved
#print axioms Setup.buffers_eq
#print axioms Setup.begin
#print axioms Setup.inputs
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Pairing
