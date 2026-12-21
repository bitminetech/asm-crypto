import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationJourney
import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerFlow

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

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Baseline (Address)
inductive Combining (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | call {i x e y} (l : Linear)
      (run : FramedSchedule (Crypto.Kzg.G1Lincomb.ARM64.programs (CellRoutine.target (Combination.call l) ctx.place.base))
        env modelStep (modelEnvironment env) i x e y) : Combining ctx env i x e y

open Crypto.Kzg.G1Lincomb.ARM64 (programs main_walk scalar_walk)

theorem combinationFixed {base : Address} (path : LinkedExecution (programs base) s e t) :
    Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true s t := by
  induction path with
  | nil => exact ⟨rfl,Crypto.BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩
  | @step state _ op routine trace allowed running declared loaded rest later =>
    apply Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed.trans _ later
    cases routine with
    | main =>
      exact .frame (main_walk (base := base)
        (.step (routine := ()) allowed running declared loaded (.nil _ rest.first_running))).2 (by decide)
    | scalar i =>
      exact .frame (scalar_walk (base := base)
        (.step (routine := i) allowed running declared loaded (.nil _ rest.first_running))).2 (by decide)
    | add i =>
      exact .frame (Crypto.BlsG1Add.Standard.ARM64.family_platform
        (base := Crypto.Kzg.G1Lincomb.ARM64.receiver base .sum)
        (.step (routine := i) allowed running declared loaded (.nil _ rest.first_running))) (by decide)


theorem combination {k : Linear} {z : Linear.Header}
    (accept : Contains child (Combining ctx)) (g : Rights ctx s)
    (site : Combination.Site ctx.place rom k l v a z u s)
    (path : Path ctx.place s e (Combination.launch ctx.place k s))
    (run : Combination.Child.Run site.child f t) :
    Flow ctx child s (e ++ f) t := by
  have first := Flow.wrapper (child := child) g path
  have inner := run.path
  rw [site.setup.launched.2.1] at inner
  exact first.append (.linked first.next (combinationFixed inner) inner
    (fun env {_ _ _} way => .call (accept env (.call k way))))

theorem firstTerm (hash : Contains child (Computing ctx img)) (mul : Contains child (Multiplying ctx))
    (g1 : Contains child (Combining ctx)) (g : Rights ctx s)
    (r : Delivery.Journey j rom a xs log weight front body t) :
    Flow ctx child s (xs ++ log ++ weight ++ front ++ body) t := by
  have first := challenge hash g r.segment
  have second := first.append (powers mul first.next r.run)
  rw [List.append_assoc (xs ++ log ++ weight)]
  exact second.append (combination g1 second.next r.result.site r.result.path r.result.body)

#print axioms combinationFixed
#print axioms combination
#print axioms firstTerm
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
