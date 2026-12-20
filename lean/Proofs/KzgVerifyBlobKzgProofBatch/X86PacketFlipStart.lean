import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketFlipPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketFront
set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.X86_64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)


structure Accesses (ctx : Context) (r : Region) (cfg : Address) (s : Cpu) : Prop where
  separate : (pointRegion (setupAddress cfg)).Disjoint r
  away : (frameRegion s).Disjoint r
  loadedImage : ∀ r : Crypto.BlsG2Neg.X86_64.Image, loaded r.bytes (r.address (target ctx)) s
  stackAligned : (stack s).toNat % 16 = 8
  stackRoom : 128 ≤ (stack s).toNat
  returnCanonical : canonical (s.mem.readSize .q (stack s)) = true
  sourceAligned : (source s).toNat % 8 = 0
  sourceExtent : (pointRegion (source s)).Valid
  frameExtent : (frameRegion s).Valid
  returnExtent : (returnRegion s).Valid
  codeExtent : ∀ r, (codeRegion (target ctx) r).Valid
  fpModulusExtent : (fpModulus (target ctx)).Valid
  constants : Crypto.BlsFpNeg.X86_64.memoryWords s (fpModulus (target ctx)).base = Crypto.BlsFpNeg.modulusWords
  frameSource : (frameRegion s).Disjoint (pointRegion (source s))
  separation : ∀ p, (scope (target ctx) s).shared p → ¬(scope (target ctx) s).exclusive p
  callerCode : ∀ p, (∃ r, (codeRegion (target ctx) r).Contains p) → canonical p = true ∧ ctx.auth.executable p
  callerRead : ∀ p, (pointRegion (source s)).Contains p ∨ (returnRegion s).Contains p ∨
    (frameRegion s).Contains p ∨ (fpModulus (target ctx)).Contains p →
    canonical p = true ∧ ctx.auth.readable p
  callerWrite : ∀ p, (scope (target ctx) s).exclusive p → canonical p = true ∧ ctx.auth.writable p

structure Setup (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : Cpu)
    extends PacketFront.Front ctx r cfg out .flip s where
  access : Accesses ctx r cfg cpu
  settings : Settings cfg (byteView cpu.mem) v.setup

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address} {s t u : Cpu} {a : Batch}

theorem Setup.site (h : Setup ctx v r cfg out s) : Site ctx r cfg h.cpu := by
  obtain ⟨_,pc,ret,src,arg,_,_,live⟩ := h.enter
  have g := h.access
  exact {
    src := src
    dst := arg
    ret := ret
    separate := g.separate
    away := g.away
    pc := pc
    live := live
    loadedImage := g.loadedImage
    stackAligned := g.stackAligned
    stackRoom := g.stackRoom
    returnCanonical := g.returnCanonical
    sourceAligned := g.sourceAligned
    sourceExtent := g.sourceExtent
    frameExtent := g.frameExtent
    returnExtent := g.returnExtent
    codeExtent := g.codeExtent
    fpModulusExtent := g.fpModulusExtent
    constants := g.constants
    frameSource := g.frameSource
    separation := g.separation
    callerCode := g.callerCode
    callerRead := g.callerRead
    callerWrite := g.callerWrite }

structure Trace where
  front : Events
  body : Events

def Trace.steps (tr : Trace) := tr.front.length + tr.body.length

inductive Enter (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : Cpu) :
    Trace → Cpu → Prop where
  | mk {e u} (h : Setup ctx v r cfg out s) (run : Run ctx v r cfg h.cpu e u) :
    Enter ctx v r cfg out s ⟨PacketFront.headLog ctx .flip s,e⟩ u

theorem Enter.result {tr : Trace} (h : Enter ctx v r cfg out s tr u)
    (ready : Ready r v.capacity v.blobs.size) (before : Copied v r (byteView s.mem) a) :
    u.rip = link ctx ∧ PointArgs.sp u = PointArgs.sp s ∧
    Flipped v r (byteView u.mem) a ∧ tr.steps ≤ 8 + 217 := by
  cases h with
  | mk setup run =>
    have pre := before.leading ready (Differences.Leading.all (x := 525080)
      ready (by have := ready.space;omega) setup.keeps) le_rfl (by have := ready.space;omega)
    obtain ⟨pos,stack,after,cost⟩ := run.result pre
    refine ⟨pos,?_,after,Nat.add_le_add (PacketFront.length ctx .flip s) cost⟩
    rw [stack,setup.stack,BitVec.sub_add_cancel]

theorem Setup.pair (h : Setup ctx v r cfg out s) (g : Setup ctx v r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (same : PointArgs.sp s = PointArgs.sp t) :
    ∃ tr u z, Enter ctx v r cfg out s tr u ∧ Enter ctx v r cfg out t tr z := by
  obtain ⟨head,stack⟩ := h.toFront.pair g.toFront same
  obtain ⟨_,u,z,b,c⟩ := h.site.pair g.site ready stack h.settings g.settings
  refine ⟨_,u,z,.mk h b,?_⟩
  rw [head]
  exact .mk g c

#print axioms Setup.site
#print axioms Enter.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
