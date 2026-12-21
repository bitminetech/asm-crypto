import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationWeighted
import Proofs.KzgVerifyCellKzgProofBatch.ARMLinearFlow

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

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Entrance.Challenge (Invocation Delivery)
variable {img : Image} {rom : Rom} {a : Values}
  {es : Array CellChallenge.Entry} {h : Invocation ctx.place l v u p ys ps es s}
  {j : Delivery img h ctx.parent} {xs log weight front body zero totals setup callLog domain shifts reset rowsLog
    args resultLog weights layout final : Log}

inductive Adding (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | add {i x e y}
      (run : FramedSchedule (fun _ : Unit => Crypto.Kzg.FrAdd.ARM64.program (Entrance.Sum.target ctx.place))
        env modelStep (modelEnvironment env) i x e y) : Adding ctx env i x e y

theorem addition (accept : Contains child (Adding ctx)) (g : Rights ctx s)
    (run : Crypto.Poly1305.ARM64.Replay (Crypto.Kzg.FrAdd.ARM64.program (Entrance.Sum.target ctx.place))
      s Crypto.Kzg.FrAdd.ARM64.code e (Crypto.Kzg.FrAdd.ARM64.execute s)) : Flow ctx child s e (Crypto.Kzg.FrAdd.ARM64.execute s) := by
  have path := Crypto.ARM64.Linked.replay_linked
    (imageAt := fun _ : Unit => Crypto.Kzg.FrAdd.ARM64.program (Entrance.Sum.target ctx.place))
    (routine := ()) run
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrAdd.ARM64.verified_code.2)
  have fixed : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s
      (Crypto.Kzg.FrAdd.ARM64.execute s) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame _ Crypto.Kzg.FrAdd.ARM64.code s (by decide +kernel)
  exact .linked g (.frame fixed (by decide)) path (fun env {_ _ _} way => .call (accept env (.add way)))

theorem sumPrefix (accept : Contains child (Adding ctx)) (g : Rights ctx s)
    (r : Entrance.Sum.Reach ctx.place l v p a u s i t e) : Flow ctx child s e t := by
  induction r with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.head)
    have run := enter.append (addition accept enter.next turn.add.replay)
    have store := run.append (.wrapper run.next turn.store)
    exact store.append (.wrapper store.next turn.tail)

theorem sums (accept : Contains child (Adding ctx)) (g : Rights ctx s)
    (r : Entrance.Sum.Loop ctx.place l v p a u s e t) : Flow ctx child s e t := by
  cases r with
  | finish reach _ last _ =>
    have middle := sumPrefix accept g reach
    exact middle.append (.wrapper middle.next last)

theorem accumulated
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Adding ctx)) (g : Rights ctx s)
    (r : Delivery.Accumulated j rom a xs log weight front body zero totals t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals) t := by
  have first := firstTerm hash mul g1 g r.journey
  have cleared := first.append (.wrapper first.next r.clear.path)
  exact cleared.append (sums add cleared.next r.loop)

theorem weighted
    (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (add : Contains child (Adding ctx)) (g : Rights ctx s)
    (r : Delivery.Weighted j rom a xs log weight front body zero totals setup callLog t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals ++ setup ++ callLog) t := by
  have first := accumulated hash mul g1 add g r.previous
  rw [List.append_assoc (xs ++ log ++ weight ++ front ++ body ++ zero ++ totals)]
  exact first.append (combination g1 first.next r.result.site r.result.path r.result.body)

#print axioms addition
#print axioms sumPrefix
#print axioms sums
#print axioms accumulated
#print axioms weighted
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
