import Proofs.KzgRecoverCellsAndKzgProofs.X86Flow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Crypto.Kzg.VerifyCellKzgProofBatch (RowTrace ValidationLoop)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.KzgCellIndices.X86_64 (instructions invocation_member invocationCode frame_platform loadCount)
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (target)
open Crypto.Poly1305.X86_64 (ScheduledExecution)
open Crypto.BlsXmd.X86_64 (stable_of_platform)
open Crypto.X86_64 (scalar_platform_frame)

def indexBase (ctx : Context) := ctx.place.base - 3104#64

structure Text (ctx : Context) : Prop where
  indices : ∀ j < Crypto.Keccak256.byteLength instructions,
    ctx.parent.protected (indexBase ctx + BitVec.ofNat 64 j)

inductive Decoder (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | parser {i x e y} (entry : Cpu) (run : LinkedSchedule
      (Crypto.Kzg.BlobToPoly.X86_64.family (Parse.target ctx.place.base))
      (Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse.parserAuthority (Parse.target ctx.place.base) entry ctx.place.auth) env i x e y) :
      Decoder ctx env i x e y
  | index {i x e y} (run : ScheduledExecution instructions (indexBase ctx) ctx.place.auth env i x e y) :
      Decoder ctx env i x e y


theorem screen (accept : Contains child (Decoder ctx)) (text : Text ctx) (g : Rights ctx s)
    (pc : s.rip = ctx.place.base)
    (path : Entrance.Blocks.ScreenPath ctx.place v s e t) : Flow ctx child s e t := by
  cases path with
  | early r => exact .wrapper g r
  | @scan xs ys zs out entry check resume =>
    have front := Flow.wrapper (child := child) g entry
    unfold Entrance.Blocks.ScanReplay at check
    rw [pc] at check
    have mid : Flow ctx child (Entrance.Blocks.invoked s v) ys (Entrance.Blocks.inspected s v) := by
      refine ⟨?_,⟨g.perm⟩,check.borrowed_accesses g.perm,?_⟩
      · apply stable_of_platform
        have checked : (Crypto.Poly1305.X86_64.scalarShape loadCount.op).isSome = true := by decide +kernel
        obtain ⟨⟨form,eq⟩,_⟩ := Option.isSome_iff_exists.mp checked
        exact (frame_platform (invocationCode v.indices) (X86.step loadCount (Entrance.Blocks.invoked s v))
          (fun _ h => invocation_member v.indices h)).trans
          (scalar_platform_frame loadCount _ ⟨form,eq⟩)
      · intro env tick m same
        obtain ⟨n,way,held⟩ := check.scheduled env g.perm text.indices tick m same
        exact ⟨n,.call (accept env (.index way)),held⟩
    exact (front.append mid).append (.wrapper mid.next resume)

theorem cell (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Entrance.Rows.Visit ctx.place l v u ys s e f d t) : Flow ctx child s (e ++ f ++ d) t := by
  have head := Flow.wrapper (child := child) g h.guardPath
  have front := head.append (.wrapper head.next h.prefixRun)
  have text : Held (Crypto.Kzg.BlobToPoly.X86_64.family (Parse.target ctx.place.base)) ctx.parent :=
    fun j k hk => g.perm.exec _ (h.invoke.site.codeExec j k hk).2.1
  exact front.append (.linked front.next h.result.path (Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse.parserRights g.perm) text
    (fun env {_ _ _} run => accept env (.parser _ run)))

#print axioms screen
#print axioms cell
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
