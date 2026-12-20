import Proofs.KzgVerifyImpl.ARMAmbient
import Proofs.KzgVerifyBlobKzgProof.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions acceleratedKeySHAEnvironment fetch_same_cells)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Wrapper.Follow (CapacityStep capacityOp Literal capacity_effect literalAccess sized)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {base : Address} {sc : BorrowScope} {s t u : State} {e f : List InstructionObservation}

open Wrapper (delta)
inductive UnitImage where
  | origin (i : Image)
  | point (c : Phase) (which : c.point) (i : KzgValidateG1.ARM64.ImageKind)
  | parser (i : Crypto.Kzg.BlobToPoly.ARM64.Image)
  | hash (img : Crypto.Kzg.Challenge.ARM64.Image) (i : Crypto.Kzg.Challenge.ARM64.Routine)
  | evaluate (i : Crypto.Kzg.Evaluate.ARM64.Part)
  | worker (i : Crypto.Kzg.VerifyImpl.ARM64.Stages.UnitImage)

def image (base : Address) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .point c _ i => KzgValidateG1.ARM64.imageAt (base + BitVec.ofInt 64 (delta c)) i
  | .parser i => Crypto.Kzg.BlobToPoly.ARM64.imageAt (base + BitVec.ofInt 64 (delta .parse)) i
  | .hash img i => Crypto.Kzg.Challenge.ARM64.text img (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)) i
  | .evaluate i => Crypto.Kzg.Evaluate.ARM64.imageAt (base + BitVec.ofInt 64 (Wrapper.Follow.delta .evaluate)) i
  | .worker i => Crypto.Kzg.VerifyImpl.ARM64.Stages.image (base + BitVec.ofInt 64 (delta .verify)) i



theorem place {α : Type} {localCode : α → Arm64.Program}
    (which : α → UnitImage) (eq : ∀ i, image base (which i) = localCode i)
    (run : LinkedExecution localCode s e t) : LinkedExecution (image base) s e t := by
  induction run with
  | nil a live => exact .nil a live
  | @step before out op im log allowed running pc fetch _ ih =>
    refine @LinkedExecution.step UnitImage (image base)
      before out op (which im) log allowed running ?_ ?_ ih
    · rw [eq];exact pc
    · rw [eq];exact fetch


def hashAddress (base : Address) (img : Crypto.Kzg.Challenge.ARM64.Image) :=
  Crypto.Kzg.Challenge.ARM64.address img (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)) .hash

inductive Scheduled (base : Address) {sc : BorrowScope} (env : BorrowEnvironment sc (fun _ => True))
    (step : Arm64.Instr → Machine → Machine → Prop) (advance : Nat → Machine → Machine) :
    Nat → Machine → List InstructionObservation → Machine → Prop where
  | scalar {tick s e t} (run : FramedSchedule (image base) env step advance tick s e t) :
      Scheduled base env step advance tick s e t
  | capacity {tick s t r c} (run : CapacityStep base c (advance tick s).cpu r t.cpu)
      (instruction : step (capacityOp c) (advance tick s) t) :
      Scheduled base env step advance tick s [r] t
  | sha {tick s t trace} (img : Crypto.Kzg.Challenge.ARM64.Image) (fast : img.fast = true)
      (run : Crypto.ARM64.SHA.runScheduledFramed (hashAddress base img) (acceleratedKeySHAEnvironment env)
        (List.length trace) tick s = some (t,trace)) :
      Scheduled base env step advance tick s (trace.map Crypto.ARM64.SHA.Event.observation) t
  | append {tick s t u e f} (one : Scheduled base env step advance tick s e t)
      (two : Scheduled base env step advance (tick + e.length) t f u) :
      Scheduled base env step advance tick s (e ++ f) u

def Allowed (sc : BorrowScope) (e : List InstructionObservation) :=
  ∀ a ∈ e, CallAccess sc (observedAccessEvent a)

structure Realized (base : Address) (sc : BorrowScope) (s : State)
    (e : List InstructionObservation) (t : State) : Prop where
  perm : ScopedPermissions sc t.mem
  access : Allowed sc e
  run : ∀ (env : BorrowEnvironment sc (fun _ => True)) (fp : BitVec 32) (tick : Nat) (x : State),
    CPUProjection s = CPUProjection x → SameCellsOn sc.protected s.mem x.mem →
    ∃ y, Scheduled base env modelStep (modelEnvironment env) tick ⟨x,fp⟩ e ⟨y,fp⟩ ∧
      CPUProjection t = CPUProjection y ∧ SameCellsOn sc.protected t.mem y.mem

theorem Realized.append (a : Realized base sc s e t) (b : Realized base sc t f u) :
    Realized base sc s (e ++ f) u := by
  refine ⟨b.perm,fun x m => (List.mem_append.mp m).elim (a.access x) (b.access x),?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,left,p,q⟩ := a.run env fp tick x cpu mem
  obtain ⟨z,right,r,w⟩ := b.run env fp (tick + e.length) y p q
  exact ⟨z,.append left right,r,w⟩

theorem Realized.scalar (g : ScopedPermissions sc s.mem)
    (h : LinkedExecution (image base) s e t) : Realized base sc s e t := by
  have access := h.borrowed_accesses g
  refine ⟨g.transport h.keeps_permissions,access,?_⟩
  intro env fp tick x cpu mem
  obtain ⟨y,run,regs,cells⟩ := h.scheduled_owned env access tick x cpu mem
  exact ⟨y,.scalar (lift_schedule run fp),regs,cells⟩

#print axioms place
#print axioms Realized.append
#print axioms Realized.scalar

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
