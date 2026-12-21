import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}



theorem beginLoop (map : Mapped u.mem s.mem) (h : Clear.Empty c l v u ys s) :
    Cursor c l v u ys 0 (move .init s) ∧ At c .test (move .init s) := by
  have fr : Stage c l v u ys 0 s := ⟨h.toParsed,map,h.image,h.base,h.roots,h.values⟩
  have eq : Stable s (move .init s) ∧ (move .init s).readReg64 .x26 = 0 ∧
      (move .init s).pc = s.pc + 4#64 := by
    simp (config := {decide := true}) [Stable,bank,move,code,runDecoded,execInstWithSvc,
      execMoveWide,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write]
  refine ⟨⟨fr.same eq.1,by rw [eq.2.1]; rfl⟩,?_⟩
  rw [At,eq.2.2,h.pc,BitVec.add_assoc]
  rfl

theorem start_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    blockLog .init s = blockLog .init t := by
  simp (config := {decide := true}) [blockLog,code,decodedEvents,pc,sp,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg64,State.writeReg,State.advancePC,RegFile.write]

#print axioms beginLoop
#print axioms start_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
