import Proofs.BlsPairingCheck.RISCVSerial
import Proofs.KzgVerifyBlobKzgProofBatch.PacketAccess
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketBuild

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs NativePacket Sums)
open Crypto.BlsPairingCheck.RISCV64 (buffers Begin Inputs SamePublic Outcome instructionBound)
open Crypto.Kzg.BatchImages.Workspace (slot)

open Crypto.BlsPairingCheck.RISCV64 (AffineData GroupData FinalData OneData CodeFixed)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure Resources (ctx : Context) (r : Region) (out : Address) (s : CPU) : Prop where
  access : Differences.Space r out (Crypto.BlsPairingCheck.RISCV64.stack s).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  stackAligned : (Crypto.BlsPairingCheck.RISCV64.stack s).child.toNat % 16 = 0
  placed : Crypto.BlsPairingCheck.RISCV64.Placed s s
  code : CodeFixed (layout r out) s
  perm : ScopedPermissions ctx.parent s.mem
  links : ∀ site : Crypto.BlsPairingCheck.RISCV64.Site, (site.linkValue s.pc).toNat % 2 = 0
  affine : AffineData s ctx.parent (layout r out)
  group : GroupData s ctx.parent (layout r out)
  final : FinalData s ctx.parent (layout r out)
  one : OneData s ctx.parent (layout r out)
  fits : (Crypto.BlsPairingCheck.RISCV64.stack s).fits
  exitData : Crypto.BlsPairingCheck.RISCV64.ExitData s

structure Setup (ctx : Context) (r : Region) (cfg out : Address) (s : CPU)
    extends PacketFront.Front ctx r cfg out .check s where
  resources : Resources ctx r out cpu

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address} {s t : CPU} {a : Batch}

theorem Setup.preserved (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) s.mem v.setup a) :
    NativePacket (pairs r) h.cpu.mem v.setup a := before.move ready h.keeps

theorem Setup.buffers_eq (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) s.mem v.setup a) : buffers h.cpu = layout r out := by
  obtain ⟨_,_,_,p,w,o,_⟩ := h.enter
  have count := (h.preserved ready before).count
  unfold buffers
  rw [p,w,o]
  change BlsPairingCheck.Layout.mk _ _ _ (h.cpu.mem.read64 (pairs r)).toNat = _
  rw [count]
  rfl

theorem Setup.begin (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) s.mem v.setup a) :
    Begin h.cpu ctx.parent := by
  have g := h.resources
  refine ⟨?_,g.placed,g.fits,g.stackAligned,?_,g.perm,g.links,g.exitData⟩
  · rw [h.buffers_eq ready before]
    exact g.access.access ready
  · rw [h.buffers_eq ready before]
    exact g.code

theorem Setup.inputs (h : Setup ctx r cfg out s) (ready : Ready r v.capacity v.blobs.size)
    (before : NativePacket (pairs r) s.mem v.setup a) :
    Inputs h.cpu ctx.parent (buffers h.cpu) (packet (pairs r) s.mem) := by
  have g := h.resources
  have ok := h.preserved ready before
  rw [h.buffers_eq ready before,before.same ok]
  exact ⟨⟨ok.inputs (out := out),g.affine,g.group⟩,g.final,g.one⟩

#print axioms Setup.preserved
#print axioms Setup.buffers_eq
#print axioms Setup.begin
#print axioms Setup.inputs
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Pairing
