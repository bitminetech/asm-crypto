import Proofs.KzgEvaluate.ARMHitPath
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

abbrev Resolved := Answer

def shortExit (s : State) := runDecoded hitExit s
def shortEvents (s : State) := decodedEvents hitExit s

theorem Selected.exit {es : List (InstructionObservation)} (h : Selected c s u i es)
    (ans : residue (view s) (slot c.req.input i).base = FrInverse.encodeValue (c.req.answer (view c.entry))) :
    c.Path u (shortEvents u) (shortExit u) ∧ Answer c (shortExit u) := by
  have r := h.running
  have a := r.active.ready
  have eq : shortExit u = u.setPC (u.pc + 252#64) := by rw [shortExit,hitExit_bytes];rfl
  have live : (shortExit u).status = .Running := by rw [eq];exact r.live
  have p : c.Path u (shortEvents u) (shortExit u) := segment fragments.hitExitOK h.pc a.code live
  have m : (shortExit u).mem = u.mem := by rw [eq];rfl
  have regs : Registers c.entry (shortExit u) := by
    rw [eq]
    obtain ⟨f,g,h,i,j,k,l⟩ := r.regs
    exact ⟨f,g,h,i,j,k,l⟩
  refine ⟨p,⟨⟨r.active.same p m,regs,live,r.mulCode⟩,?_⟩,?_⟩
  · rw [eq,State.setPC,h.pc];simp only [BitVec.add_assoc];rfl
  · unfold view;rw [m];exact h.result.trans ans

theorem short_public {es : List (InstructionObservation)} (h : Selected c s u i es) (g : Selected d t v i es)
    (same : Public c d) :
    shortEvents u = shortEvents v ∧ (shortEvents u).length ≤ 1 := by
  have pc : u.pc = v.pc := by rw [h.pc,g.pc,same.base]
  have sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  change u.sp = v.sp at sp
  rw [shortEvents,shortEvents,hitExit_bytes]
  simp [hitExitOps,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,State.setPC,pc,sp]

end Crypto.Kzg.Evaluate.ARM64
