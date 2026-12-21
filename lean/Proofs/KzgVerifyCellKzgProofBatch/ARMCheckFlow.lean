import Proofs.KzgVerifyCellKzgProofBatch.ARMFramedSerial
import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketPair
import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketFlow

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

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary)

inductive Checking (ctx : Context) (env : BorrowEnvironment ctx.parent (fun _ => True)) :
    Nat → Machine → Log → Machine → Prop where
  | pair {i x e y} (run : FramedSchedule
      (Crypto.BlsPairingCheck.ARM64.programAt (CellRoutine.target Finish.site ctx.place.base))
      env modelStep (modelEnvironment env) i x e y) : Checking ctx env i x e y

theorem check {m : Machine} (point : Contains child (Points ctx)) (flip : Contains child (Twisting ctx))
    (pair : Contains child (Checking ctx)) (g : Rights ctx s)
    (run : Packing.Complete ctx.place l v u s e m) : Flow ctx child s e m.cpu := by
  cases run with
  | @mk xs ys t y call build args _ exec result _ _ =>
    have first := packet point flip g build
    have enter := first.append (.wrapper first.next args.here.path)
    unfold Crypto.BlsPairingCheck.ARM64.Call.Run at exec
    have path := framedSerial exec result.live
    have abi := result.abi
    change LinkedExecution _ call.cpu ys m.cpu at path
    rw [args.cpu] at path abi
    exact enter.append (.linked enter.next (.abi abi) path
      (fun env {_ _ _} way => .call (pair env (.pair way))))

#print axioms check
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
