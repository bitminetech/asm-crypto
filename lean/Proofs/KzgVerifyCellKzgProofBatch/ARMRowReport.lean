import Proofs.KzgVerifyCellKzgProofBatch.ARMRowEdge

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows.Edge

open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def report (proof : Bool) (s : State) := runDecoded (code (.reject proof)) s

structure Failed (c : Context) (proof : Bool) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset (.reject proof))
  image : Installed c s
  live : s.status = .Running

variable {c : Context} {proof : Bool} {s t : State}

theorem Failed.effect (h : Failed c proof s) :
    let u := report proof s
    u.readReg64 .x0 = (if proof then 14 else 13) ∧
    u.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  cases proof <;> simp (config := {decide := true}) [report,code,runDecoded,execInstWithSvc,
    execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,
    RegFile.read,RegFile.write,State.setPC,h.pc,h.live,BitVec.add_assoc,offset,next,Blocks.offset]

theorem Failed.path (h : Failed c proof s) :
    Path c s (decodedEvents (code (.reject proof)) s) (report proof s) :=
  replay _ s h.pc h.image h.effect.2.2.2.2

theorem Failed.paired (h : Failed c proof s) (g : Failed c proof t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (report proof s) ∧ Path c t log (report proof t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : decodedEvents (code (.reject proof)) s = decodedEvents (code (.reject proof)) t := by
    cases proof <;> simp (config := {decide := true}) [code,decodedEvents,instructionObservation,
      dataAccesses,execInstWithSvc,execMoveWide,State.advancePC,State.writeReg,State.writeReg64,
      State.setPC,pc,sp]
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases proof <;> rfl

#print axioms Failed.effect
#print axioms Failed.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows.Edge
