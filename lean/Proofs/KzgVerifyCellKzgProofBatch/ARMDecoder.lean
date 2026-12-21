import Proofs.KzgVerifyCellKzgProofBatch.ARMFlow
import Proofs.KzgValidateG1.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Crypto.ARM64.Imported (BorrowEnvironment)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.KzgCellIndices.ARM64
open Crypto.Poly1305.ARM64 (decodeAt localInstruction)
open Crypto.BlsG2Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked Platform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {ctx : Context} {s t u : State} {child : Extension ctx} {a b d : Log} {v : Input} {l : Layout}

def Contains {ctx : Context} (child piece : Extension ctx) :=
  ∀ (env : BorrowEnvironment ctx.parent (fun _ => True)) {i x e y}, piece env i x e y → child env i x e y

def indexCode (ctx : Context) (_ : Unit) := image (ctx.place.base - 672#64)

inductive Decoder (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | point {i x e y} (run : FramedSchedule (Crypto.KzgValidateG1.ARM64.imageAt (Validate.target ctx.place.base))
      env modelStep (modelEnvironment env) i x e y) : Decoder ctx env i x e y
  | parser {i x e y} (run : FramedSchedule (Crypto.Kzg.BlobToPoly.ARM64.imageAt (Parse.target ctx.place.base))
      env modelStep (modelEnvironment env) i x e y) : Decoder ctx env i x e y
  | indices {i x e y} (run : FramedSchedule (indexCode ctx)
      env modelStep (modelEnvironment env) i x e y) : Decoder ctx env i x e y

theorem indexPlatform (h : LinkedExecution (indexCode ctx) s a t) : Platform s t := by
  have cert : ∀ j : Fin 11, ((decodeAt image (4 * j.val)).map keepsPlatform).getD true = true := by
    decide +kernel
  induction h with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    have good := fetched_checked instructions (ctx.place.base - 672#64) state.pc op 11
      (by decide +kernel) cert declared
    exact RegisterFrame.trans (frame_checked _ _ good) later

theorem screen (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (pc : s.pc = ctx.place.base)
    (path : Entrance.Blocks.ScreenPath ctx.place v s a t) : Flow ctx child s a t := by
  cases path with
  | early h => exact .wrapper g h
  | @scan xs ys zs out entry check resume =>
    have front := Flow.wrapper (child := child) g entry
    have localOps : (pointerCode v.indices).all localInstruction = true := by
      have guardAllowed : localInstruction guardEmpty = true := by decide +kernel
      have loadAllowed : localInstruction loadCount = true := by decide +kernel
      simp [pointerCode,invocationCode,loadAllowed,guardAllowed,scan_local]
    have linked : LinkedExecution (indexCode ctx) (Entrance.Blocks.invoked s v) ys
        (Entrance.Blocks.inspected s v) := by
      unfold Entrance.Blocks.ScanReplay at check
      rw [pc] at check
      exact Crypto.ARM64.Linked.replay_linked (routine := ()) check localOps
    have mid := Flow.linked (child := child) front.next (Fixed.of_full (indexPlatform linked)) linked
      (fun env {_ _ _} h => .call (accept env (.indices h)))
    exact (front.append mid).append (.wrapper mid.next resume)

theorem point {r : PointRow} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Validate.Segment r ctx.place s a b t) : Flow ctx child s (a ++ b) t := by
  have front := Flow.wrapper (child := child) g h.prefixRun
  exact front.append (.linked front.next
    (.frame (Crypto.KzgValidateG1.ARM64.path_platform h.callRun) (by decide)) h.callRun
    (fun env {_ _ _} run => .call (accept env (.point run))))

theorem cell {p ys} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Cells.Visit ctx.place l v u p ys s a b d t) : Flow ctx child s (a ++ b ++ d) t := by
  have guard := Flow.wrapper (child := child) g h.guardPath
  have front := guard.append (.wrapper guard.next h.prefixRun)
  exact front.append (.linked front.next (.abi h.result.abi) h.result.path
    (fun env {_ _ _} run => .call (accept env (.parser run))))

#print axioms indexPlatform
#print axioms screen
#print axioms point
#print axioms cell
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
