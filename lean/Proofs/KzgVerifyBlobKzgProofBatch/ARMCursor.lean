import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopyEntry
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptStep

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Cursor
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (Address Region Authority)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Loops (Back back)

def ops : List Instr := [.addSubImm .W64 .ADD .x28 .x28 160 false]
def updated (s : State) := runDecoded ops s
def next (s : State) := runDecoded (back .transcript) (updated s)
def log (s : State) := decodedEvents ops s ++ decodedEvents (back .transcript) (updated s)

theorem linked {p : Placement} (h : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) 548 ops = true := by
  have all : arm64ShaCalls.all (fun q => checkStraightLine (Calls.program q) 548 ops) = true :=
    by decide +kernel
  exact List.all_eq_true.mp all p h

theorem effect (s : State) :
    (updated s).readReg64 .x28 = s.readReg64 .x28 + 160#64 ∧ (updated s).sp = s.sp ∧
    (updated s).mem = s.mem ∧ (updated s).status = s.status := by
  simp (config := {decide := true}) [updated,ops,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,State.advancePC,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,RegFile.read,RegFile.write]

structure Exit (p : Placement) (base : Address) (r : Region) (n i : Nat) (s : State) : Prop where
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + 548#64
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running
  ptr : s.readReg64 .x28 = (Transcript.record r n i).base
  jump : Back .transcript p base i n (updated s)

variable {p : Placement} {base : Address} {r : Region} {n i : Nat} {s t : State}

theorem Exit.trace (h : Exit p base r n i s) (g : Exit p base r n i t) (sp : s.sp = t.sp) :
    log s = log t := by
  have pc := h.pc.trans g.pc.symm
  have stack := (effect s).2.1.trans (sp.trans (effect t).2.1.symm)
  have last := Loops.same_trace .transcript (updated s) (updated t)
    (h.jump.pc.trans g.jump.pc.symm) stack (BitVec.eq_of_toNat_eq (h.jump.row.trans g.jump.row.symm))
    (BitVec.eq_of_toNat_eq (h.jump.count.trans g.jump.count.symm))
  rw [log,log,last.2]
  simp [ops,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,
    evalAddSub,State.advancePC,sp,pc]

theorem Exit.run (h : Exit p base r n i s) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log s) (next s) ∧
    (∀ q, r.Contains q → (next s).mem.cells q = s.mem.cells q) ∧
    (next s).readReg64 .x28 = (Transcript.record r n (i+1)).base := by
  have front := PointArgs.sequence (linked h.profile) h.pc h.code ((effect s).2.2.2.trans h.live)
  obtain ⟨path,frame⟩ := h.jump.frame r
  refine ⟨front.append path,fun q hit => (frame q hit).trans ?_,?_⟩
  · rw [(effect s).2.2.1]
  · rw [next,Loops.advance]
    change (updated s).readReg64 .x28 = _
    rw [(effect s).1,h.ptr,Transcript.cursor_next]

#print axioms linked
#print axioms effect
#print axioms Exit.trace
#print axioms Exit.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Cursor
