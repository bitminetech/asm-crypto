import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketRun
import Proofs.KzgVerifyCellKzgProofBatch.ARMPointFlow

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

open Packing (target enterLog)
open Crypto.Baseline (Address)
variable {addr : Address}

inductive Twisting (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | neg {i x e y} (run : FramedSchedule (Crypto.BlsG2Neg.ARM64.linkedImage (target ctx.place .twist))
      env modelStep (modelEnvironment env) i x e y) : Twisting ctx env i x e y

theorem twist (accept : Contains child (Twisting ctx)) (g : Rights ctx s)
    (site : Packing.Twist ctx.place l v addr s) (run : Packing.Twisted site e t) :
    Flow ctx child s (enterLog ctx.place .twist s ++ e) t := by
  have first := Flow.wrapper (child := child) g site.here.path
  have path := run.path
  have frame := run.frame.result.platform
  have stable : Fixed true site.child.cpu t :=
    ⟨frame.2.2.2,Crypto.BlsXmd.ARM64.vector_registers frame.1,fun _ => frame.1,frame.2.1,frame.2.2.1⟩
  rw [site.cpu] at path stable
  exact first.append (.linked first.next stable path
    (fun env {_ _ _} way => .call (accept env (.neg way))))

theorem packet (point : Contains child (Points ctx)) (flip : Contains child (Twisting ctx))
    (g : Rights ctx s) (run : Packing.Run ctx.place l v addr s e t) :
    Flow ctx child s e t := by
  cases run with
  | mk beginning build =>
    have start := Flow.wrapper (child := child) g beginning.run
    apply start.append
    cases build with
    | mk r =>
      have neg := pointNeg point start.next r.neg r.flipped.path
      have diff := neg.append (pointAdd point neg.next r.difference)
      have sum := diff.append (pointAdd point diff.next r.sum)
      simpa only [Packing.seriesLog,Packing.addition,if_true,Bool.false_eq_true,if_false,List.append_assoc]
        using sum.append (twist flip sum.next r.last r.written)

#print axioms twist
#print axioms packet
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
