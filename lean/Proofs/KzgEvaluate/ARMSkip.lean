import Proofs.KzgEvaluate.ARMProbePath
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

def rewindAt : Nat := 184
def scanDestination (i : Nat) := if i+1 < 4096 then scanAt else rewindAt
def skipEvents (s : State) := decodedEvents scanNext s
def skipRoot (s : State) := runDecoded scanNext s

theorem skip_public (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (idx : s.readReg64 .x25 = t.readReg64 .x25) :
    skipEvents s = skipEvents t ∧ (skipEvents s).length ≤ 5 := by
  change s.regs.regs 25#5 = t.regs.regs 25#5 at idx
  simp (config := {decide := true}) [skipEvents,scanNext_bytes,scanNextOps,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,State.setPState,pc,sp,State.readReg64,RegFile.read,RegFile.write,idx]
  all_goals split <;> exact ⟨rfl,rfl⟩

theorem skip_path (h : AtIndex c s i (scanChoice false)) (live : (skipRoot s).status = .Running) :
    c.Path s (skipEvents s) (skipRoot s) := by
  have r := h.running.active.ready
  exact segment fragments.scanNextOK h.pc r.code live

variable {es : List (InstructionObservation)}

structure Skipped (c : Context) (s t : State) (i : Nat) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t (i+1) (scanDestination i)


theorem skip_checked (h : AtIndex c s i (scanChoice false)) (hi : i < 4096) :
    Skipped c s (skipRoot s) i (skipEvents s) := by
  have run := h.running
  have r := run.regs

  have alive : (skipRoot s).status = .Running := by
    simp only [skipRoot,scanNext_effect]
    all_goals exact run.live
  have path := skip_path h alive
  have mem : (skipRoot s).mem = s.mem := by
    simp only [skipRoot,scanNext_effect] <;> rfl
  have active := run.active.same path mem
  have saved : Registers c.entry (skipRoot s) := by
    simp only [skipRoot,scanNext_effect]
    all_goals exact ⟨r.stack,r.dest,r.point,r.poly,r.roots,r.factors,r.inverse⟩
  refine ⟨path,fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem,
    ⟨⟨active,saved,alive,run.mulCode⟩,?_,?_⟩⟩
  · simp only [skipRoot,scanNext_effect,h.indexEq,scanDestination,tick_test hi]
    all_goals split
    all_goals simp only [State.setPC,State.setPState,State.writeReg64,h.pc,BitVec.add_assoc]
    all_goals rfl
  · simp only [skipRoot,scanNext_effect,h.indexEq,BitVec.ofNat_add] <;> rfl

theorem skip_pair (h : AtIndex c s i (scanChoice false)) (g : AtIndex d t i (scanChoice false)) (same : Public c d)
    (hi : i < 4096) :
    ∃ u v es, Skipped c s u i es ∧ Skipped d t v i es ∧ es.length ≤ 5 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,n⟩ := skip_public pc sp (h.indexEq.trans g.indexEq.symm)
  exact ⟨_,_,_,skip_checked h hi,by rw [e];exact skip_checked g hi,n⟩

end Crypto.Kzg.Evaluate.ARM64
