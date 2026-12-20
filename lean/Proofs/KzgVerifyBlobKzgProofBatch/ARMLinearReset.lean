import Proofs.KzgVerifyBlobKzgProofBatch.Weighted
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom request instructionBound)

open Weights (phase After)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Linked (LinkedExecution)

def reset (second : Bool) : List Instr :=
  (if second then [.addSubImm .W64 .ADD .x28 .x23 128 true,.addSubImm .W64 .ADD .x28 .x28 32 false]
   else []) ++ [.moveWide .W64 .MOVZ .x26 0 0]

def atReset (p : Bool) : Nat := if p then 840 else 724
def atLoop (p : Bool) : Nat := if p then 852 else 728
def resume (p : Bool) (s : State) := runDecoded (reset p) s
def resetLog (p : Bool) (s : State) : Events := decodedEvents (reset p) s

theorem linked (p : Bool) {q : Placement} (profile : q ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program q) (atReset p) (reset p) = true := by
  have all : (arm64ShaCalls).all (fun k => checkStraightLine (Calls.program k) (atReset p) (reset p)) = true := by
    cases p <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

structure Continue (ctx : Context) (_r : Region) (p : Bool) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running

variable {ctx : Context} {p : Bool} {s t : State} {r : Region} {v : Input} {a : Batch}

theorem entry_pc (ctx : Context) (p : Bool) :
    link ctx (phase p) = ctx.base + BitVec.ofNat 64 (atReset p) := by cases p <;> rfl

theorem effect (p : Bool) (s : State) :
    let t := resume p s
    t.pc = s.pc + (if p then 12#64 else 4#64) ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem := by
  cases p <;> simp (config := {decide := true}) [resume,runDecoded,reset,execInstWithSvc,execAddSubImm,evalAddSub,
    execMoveWide,State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]

theorem Continue.run (h : Continue ctx r p s) (pc : s.pc = link ctx (phase p)) :
    LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (resetLog p s) (resume p s) ∧
    (resume p s).pc = ctx.base + BitVec.ofNat 64 (atLoop p) ∧
    (resume p s).sp = s.sp ∧
    ∀ q, r.Contains q → (resume p s).mem.cells q = s.mem.cells q := by
  rw [entry_pc] at pc
  obtain ⟨last,stack,live,memory⟩ := effect p s
  refine ⟨?_,?_,stack,?_⟩
  · exact PointArgs.sequence (linked p h.profile) pc h.image (live.trans h.live)
  · rw [last,pc,BitVec.add_assoc]
    cases p <;> rfl
  · intro q hit
    rw [memory]

theorem reset_trace (p : Bool) (s t : State) (pc : s.pc = t.pc)
    (stack : s.sp = t.sp) : resetLog p s = resetLog p t := by
  cases p <;> simp (config := {decide := true}) [resetLog,reset,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,execMoveWide,State.writeReg,State.writeReg64,
    State.advancePC,pc,stack]

theorem reset_length (p : Bool) (s : State) : (resetLog p s).length ≤ 4 := by
  cases p
  · change 1 ≤ 4;decide
  · change 3 ≤ 4;decide

#print axioms linked
#print axioms entry_pc
#print axioms effect
#print axioms Continue.run
#print axioms reset_trace
#print axioms reset_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
