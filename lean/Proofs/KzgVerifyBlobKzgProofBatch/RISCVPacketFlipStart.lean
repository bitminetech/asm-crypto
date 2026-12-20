import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFront
set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.RISCV64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)


structure Accesses (ctx : Context) (r : Region) (cfg : Address) (s : CPU) : Prop where
  separate : (pointRegion (setupAddress cfg)).Disjoint r
  away : (frameRegion s).Disjoint r
  nativeImage : ∀ image : Image, loaded image.bytes (image.address (target ctx)) s
  baseAligned : (target ctx).toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackRoom : 224 ≤ (s.reg 2#5).toNat
  inputAligned : (source s).toNat % 8 = 0
  returnAligned : (s.reg 1#5).toNat % 2 = 0
  inputExtent : (pointRegion (source s)).Valid
  frameExtent : (frameRegion s).Valid
  imageExtent : ∀ image, (imageRegion (target ctx) image).Valid
  poolExtent : (poolRegion (target ctx)).Valid
  pool : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords s (poolRegion (target ctx)).base = Crypto.BlsFpNeg.modulusWords
  frameSource : (frameRegion s).Disjoint (pointRegion (source s))
  separation : ∀ p, (scope (target ctx) s).shared p → ¬(scope (target ctx) s).exclusive p
  nativeExecutable : ∀ image : Image, s.mem.canExec (image.address (target ctx)) (byteLength image.bytes + 2) = true
  readable : ∀ p, (pointRegion (source s)).Contains p ∨ (frameRegion s).Contains p ∨ (poolRegion (target ctx)).Contains p →
    s.mem.canRead p 1 = true
  writable : ∀ p, (scope (target ctx) s).exclusive p → s.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope (target ctx) s) s.mem

structure Setup (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : CPU)
    extends PacketFront.Front ctx r cfg out .flip s where
  access : Accesses ctx r cfg cpu
  settings : Settings cfg cpu.mem v.setup

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address} {s t u : CPU} {a : Batch}

theorem Setup.site (h : Setup ctx v r cfg out s) : Site ctx r cfg h.cpu := by
  obtain ⟨_,pc,ret,src,arg,_,_⟩ := h.enter
  have g := h.access
  exact {
    src := src
    dst := arg
    ret := ret
    separate := g.separate
    away := g.away
    pc := pc
    nativeImage := g.nativeImage
    baseAligned := g.baseAligned
    stackAligned := g.stackAligned
    stackRoom := g.stackRoom
    inputAligned := g.inputAligned
    returnAligned := g.returnAligned
    inputExtent := g.inputExtent
    frameExtent := g.frameExtent
    imageExtent := g.imageExtent
    poolExtent := g.poolExtent
    pool := g.pool
    frameSource := g.frameSource
    separation := g.separation
    nativeExecutable := g.nativeExecutable
    readable := g.readable
    writable := g.writable
    permissions := g.permissions }

structure Trace where
  front : Events
  body : Events

def Trace.steps (tr : Trace) := tr.front.length + tr.body.length

inductive Enter (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : CPU) :
    Trace → CPU → Prop where
  | mk {e u} (h : Setup ctx v r cfg out s) (run : Run ctx v r cfg h.cpu e u) :
    Enter ctx v r cfg out s ⟨PacketFront.headLog ctx .flip s,e⟩ u

theorem Enter.result {tr : Trace} (h : Enter ctx v r cfg out s tr u)
    (ready : Ready r v.capacity v.blobs.size) (before : Copied v r s.mem a) :
    u.pc = link ctx ∧ u.reg 2 = s.reg 2 ∧
    Flipped v r u.mem a ∧ tr.steps ≤ 8 + 359 := by
  cases h with
  | mk setup run =>
    have pre := before.leading ready (Differences.Leading.all (x := 525080)
      ready (by have := ready.space;omega) setup.keeps) le_rfl (by have := ready.space;omega)
    obtain ⟨pos,stack,after,cost⟩ := run.result pre
    refine ⟨pos,?_,after,Nat.add_le_add (PacketFront.length ctx .flip s) cost⟩
    exact stack.trans setup.stack

theorem Setup.pair (h : Setup ctx v r cfg out s) (g : Setup ctx v r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (same : s.reg 2 = t.reg 2) :
    ∃ tr u z, Enter ctx v r cfg out s tr u ∧ Enter ctx v r cfg out t tr z := by
  obtain ⟨head,stack⟩ := h.toFront.pair g.toFront same
  obtain ⟨_,u,z,b,c⟩ := h.site.pair g.site ready stack h.settings g.settings
  refine ⟨_,u,z,.mk h b,?_⟩
  rw [head]
  exact .mk g c

#print axioms Setup.site
#print axioms Enter.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
