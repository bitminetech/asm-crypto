import Proofs.KzgVerifyCellKzgProofBatch.ARMRowLaunch

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Blocks (Context Path)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

private theorem args_events (r : Rows) (s : State) (access : Readable r s) :
    decodedEvents (args r) s = observations s.pc s.sp (s.pc + argumentSize r)
      (match r with
        | .commitments => [[],[],load (s.sp + 88#64),load (s.sp + 16#64),[],[]]
        | .cells => [load (s.sp + 32#64),[],[]]
        | .proofs => [[],[],load (s.sp + 24#64),[]]) := by
  obtain ⟨align,read⟩ := access
  simp [State.spAligned] at align
  cases r
  case' commitments => obtain ⟨a,b⟩ := read
  all_goals
    simp (config := {decide := true}) [*,args,argumentSize,decodedEvents,instructionObservation,
      dataAccesses,observations,load,move,execInstWithSvc,execAddSubShift,evalAddSub,
      execLogicalShift,evalLogical,execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,
      checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,
      State.writeReg64,State.advancePC,BitVec.add_assoc,State.spAligned]

variable {c : Context} {r : Rows} {s t : State}

theorem Body.paired (h : Body c r s) (g : Body c r t)
    (sp : s.sp = t.sp) :
    ∃ log, Path c s log (launched c r s) ∧ Path c t log (launched c r t) ∧
      log.length = (args r).length + 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : launchLog c r s = launchLog c r t := by
    rw [launchLog,launchLog,args_events _ _ h.reads,args_events _ _ g.reads,
      h.stack,g.stack,pc,sp]
    cases r <;> rfl
  refine ⟨_,h.run,eq.symm ▸ g.run,?_⟩
  cases r <;> rfl

#print axioms Body.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
