import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationFlow
import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerDrive
import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeFlow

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

open Crypto.Kzg.FrMul.ARM64 (Invocation)
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open EthLib.Cryptography.Bls (Fr)
variable {x : Fr}

inductive Multiplying (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | mul {i x e y}
      (run : FramedSchedule (fun _ : Unit => Crypto.Kzg.FrMul.ARM64.program (Entrance.Powers.target ctx.place))
        env modelStep (modelEnvironment env) i x e y) : Multiplying ctx env i x e y

theorem multiply {c : Invocation (Entrance.Powers.target ctx.place)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (run : Multiply.Run c e) :
    Flow ctx child c.cpu e (Multiply.out c.cpu) := by
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.Kzg.FrMul.ARM64.program (Entrance.Powers.target ctx.place)) (routine := ()) run.path
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  have fixed : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved
      c.cpu (Multiply.out c.cpu) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame _ Crypto.Kzg.FrMul.ARM64.code c.cpu (by decide +kernel)
  exact .linked g (.frame fixed (by decide)) path (fun env {_ _ _} way => .call (accept env (.mul way)))


theorem powerPrefix (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (h : Entrance.Powers.Reach ctx.place l v u p x s i t e) : Flow ctx child s e t := by
  induction h with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.head)
    have run := enter.append (multiply (c := turn.site.child) accept enter.next turn.mul)
    exact run.append (.wrapper run.next turn.tail)

theorem powers (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (h : Entrance.Powers.Execution ctx.place l v u p x s e t) : Flow ctx child s e t := by
  cases h with
  | empty _ _ run _ => exact .wrapper g run
  | full _ _ _ run _ loop =>
    have start := Flow.wrapper (child := child) g run
    cases loop with
    | finish reach _ last _ =>
      have middle := powerPrefix accept start.next reach
      exact start.append (middle.append (.wrapper middle.next last))

#print axioms multiply
#print axioms powerPrefix
#print axioms powers
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
