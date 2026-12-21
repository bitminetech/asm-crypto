import Proofs.KzgG1Fft.ARMNegService
import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketBridge
import Proofs.KzgVerifyCellKzgProofBatch.ARMTermsFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Entrance
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {e f d : Log} {i : Nat}

open Packing (target entered enterLog)
open Crypto.Kzg.G1Fft.ARM64.Session.Neg (programs arm_path Route)
open Crypto.Baseline (Address)
variable {addr : Address} {last : Bool}

inductive Points (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | neg {i x e y} (run : FramedSchedule (programs (target ctx.place .flip))
      env modelStep (modelEnvironment env) i x e y) : Points ctx env i x e y
  | add {i x e y} (last : Bool) (run : FramedSchedule
      (fun r : Crypto.BlsG1Add.Standard.ARM64.Image => r.program (target ctx.place (Packing.addition last)))
      env modelStep (modelEnvironment env) i x e y) : Points ctx env i x e y

theorem negFixed (path : LinkedExecution (programs addr) s e t) : Fixed true s t := by
  induction path with
  | nil => exact .of_full (Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _)
  | @step state _ op routine _ _ _ site _ _ ih =>
    apply Fixed.trans _ ih
    cases routine with
    | wrapper => exact .frame (G1Fft.ARM64.negative_checked state addr op site) (by decide)
    | callee =>
      exact .frame (G1Fft.ARM64.fp_checked state (Crypto.BlsG1Neg.ARM64Actual.childBase addr) op site)
        (by decide)

theorem negPath {a : Crypto.BlsG1Neg.ARM64Actual.Invocation addr} (r : Route a e t) :
    LinkedExecution (programs addr) a.cpu e t := by
  obtain ⟨_,_,_,p,rfl,rfl⟩ := r
  exact arm_path p.linked

theorem pointNeg (accept : Contains child (Points ctx)) (g : Rights ctx s)
    (site : Packing.Negate ctx.place l v addr s)
    (r : Route site.child e t) : Flow ctx child s (enterLog ctx.place .flip s ++ e) t := by
  have first := Flow.wrapper (child := child) g site.here.path
  have path := negPath r
  rw [site.cpu] at path
  exact first.append (.linked first.next (negFixed path) path
    (fun env {_ _ _} way => .call (accept env (.neg way))))

theorem pointAdd (accept : Contains child (Points ctx)) (g : Rights ctx s)
    (r : Packing.Addition ctx.place last l v addr s e t) :
    Flow ctx child s (enterLog ctx.place (Packing.addition last) s ++ e) t := by
  cases r with
  | normal site run =>
    have first := Flow.wrapper (child := child) g site.here.path
    have path := run.path
    rw [site.cpu] at path
    exact first.append (.linked first.next
      (.frame (Crypto.BlsG1Add.Standard.ARM64.family_platform path) (by decide)) path
      (fun env {_ _ _} way => .call (accept env (.add last way))))

#print axioms negFixed
#print axioms negPath
#print axioms pointNeg
#print axioms pointAdd
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
