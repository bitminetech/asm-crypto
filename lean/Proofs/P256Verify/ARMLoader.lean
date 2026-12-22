import Proofs.P256ECDH.ARMLoadResult
namespace Crypto.P256.Verify.ARM64.Loader
open Crypto.P256.ECDH
open Crypto.P256.ECDH.ARM64 (LoadedPeer coordinates_of_encoding clipped_key)

open Arm64 (State)
open Crypto.Baseline
open Crypto.P256.PointLoad (bytesAt)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (initialKey outputPoint inputAt outputAt borrowScope
  Resources clipped OrdinaryReturn imageAt Restored readLimbs_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE toLE_inj)

set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

theorem restore_peer {base : BitVec 64} (c : Resources base) {out : State}
    {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) (clipped c).cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    ∃ final, LinkedExecution (imageAt base) c.cpu events final ∧ LoadedPeer base c.cpu final := by
  obtain ⟨final, path, restored, frame⟩ :=
    restore_linked_path (scope := borrowScope base c.cpu) native c.cpu rfl
  subst out
  refine ⟨final,path,⟨⟨result.restored.pc,result.restored.stack,result.restored.registers⟩,
    result.running,frame,?_⟩⟩
  have value := result.result
  rw [clipped_key,load_eq] at value
  cases h : basePoint (initialKey c.cpu) with
  | none => rw [h] at value; exact value
  | some q =>
    rw [h] at value
    simp only [Option.map_some] at value
    refine ⟨value.1,coordinates_of_encoding _ _ _ ?_⟩
    have bytes := value.2
    change outputPoint (view _ final) (outputAt c.cpu).base = _ at bytes
    simpa only [outputPoint,readLimbs_view] using bytes

end Crypto.P256.Verify.ARM64.Loader
