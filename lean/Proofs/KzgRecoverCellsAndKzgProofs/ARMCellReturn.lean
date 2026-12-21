import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellVisit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : State}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List InstructionObservation}


def following (s : State) := again (gated s)

structure Post (c : Context) (s : State) : Prop where
  image : Installed c s
  test : Grants c .result s
  back : s.readReg64 .x0 = 0 → Grants c .back (gated s)
  next : s.readReg64 .x0 = 0 → Grants c .test (following s)

def gateEvents (s : State) := decodedEvents (code .result) s
def backEvents (s : State) := decodedEvents (code .back) (gated s)

attribute [local irreducible] tested

theorem Visit.path (h : Visit c l v u ys s xs args body z) (p : Post c z) :
    Path c z (gateEvents z) (gated z) := by
  have run := replay .result _ h.answer.1 p.image p.test
  rwa [gate] at run

theorem Visit.advance (h : Visit c l v u ys s xs args body z) (p : Post c z)
    (zero : z.readReg64 .x0 = 0) (done : Checked l v (ys ++ [y]) z.mem) :
    Path c z (gateEvents z ++ backEvents z) (following z) ∧
      Here c l v u (ys ++ [y]) (following z) := by
  have r := gatedPC h.answer.1
  rw [if_pos zero] at r
  have path := h.path p
  have last := replay .back _ r (Blocks.keep path p.image) (p.back zero)
  have run : Path c z (gateEvents z ++ backEvents z) (following z) := path.append last
  obtain ⟨row,memory⟩ := h.row.gate
  obtain ⟨next,pos,frame⟩ := row.advance r
  refine ⟨run,⟨?_,pos,?_,Blocks.keep run p.image,p.next zero⟩⟩
  · rw [List.length_append,List.length_singleton]
    exact next
  · rw [memory] at frame
    exact done.frame row.table.room frame

theorem Visit.equalLog (h : Visit c l v u ys s xs args body z)
    (g : Visit c l v w ys t xs args body q) (same : stack u = stack w) :
    gateEvents z = gateEvents q ∧ backEvents z = backEvents q := by
  have pc := h.answer.1.trans g.answer.1.symm
  have status := h.answer.2.status.trans g.answer.2.status.symm
  have pos : (gated z).pc = (gated q).pc := by
    rw [gatedPC h.answer.1,gatedPC g.answer.1,status]
  have sp : z.sp = q.sp := by rw [h.row.bindings.sp,g.row.bindings.sp,same]
  have top : (gated z).sp = (gated q).sp := by
    rw [h.row.gate.1.bindings.sp,g.row.gate.1.bindings.sp,same]
  constructor
  · rw [gateEvents,gateEvents,gate_log,gate_log,pc,sp,pos]
  · exact (same_trace _ _ pos top (h.row.gate.1.current.trans g.row.gate.1.current.symm)
      (BitVec.toNat_inj.mp (h.row.gate.1.size.trans g.row.gate.1.size.symm))).2

#print axioms Visit.path
#print axioms Visit.advance
#print axioms Visit.equalLog
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
