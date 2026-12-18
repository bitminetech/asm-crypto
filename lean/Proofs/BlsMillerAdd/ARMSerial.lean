import Proofs.BlsMillerAdd.ARMRecord
import Proofs.BlsMiller.ARMABI

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (ModeledCPUABI runDecoded)
open Crypto.BlsMiller (Inputs)
open Crypto.BlsMiller.ARM64 (Path Trace)
open Crypto.BlsG2Double (pointValue)
open Crypto.Poly1305 (Word)

structure Transcript (base : Word) (s : State) (es : Trace) : Prop where
  phases : ∃ before front middle back,
    Start base s front ∧ Record base (locations s) (captured s) middle ∧
    Epilogue base s before back ∧ es = front ++ middle ++ back

structure Outcome (s out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  link : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI s out
  line : pointValue out.mem (locations s).line = (result (locations s) s.mem).line
  point : pointValue out.mem (locations s).t = (result (locations s) s.mem).point

variable {base : Word} {s t : State} {es fs : Trace}

theorem serial (a : Entry base s) (inputs : Inputs (locations s) s.mem) :
    ∃ out es, Path true base s es out ∧ Outcome s out ∧ Transcript base s es := by
  obtain ⟨front,start⟩ := a.start
  have orig := start.cap.original a.ctx.bounds.space.toExtents
  obtain ⟨middle,before,run⟩ := body start.ready (orig.inputs inputs)
  have exit : Exit base s before := ⟨run.ctx,run.live,run.pc,run.sp,run.saved⟩
  obtain ⟨back,finish⟩ := exit.finish a start.cap
  have frame := ((capture_frame s).trans run.frame).trans (release_frame before)
  have r := finish.effect
  have value := run.outputs
  rw [orig.add rfl] at value
  have record := run.record
  refine ⟨runDecoded release before,_,(start.path.append run.path).append finish.path,
    ⟨r.status,r.link,r.live,r.abi frame,?_,?_⟩,⟨before,front,middle,back,start,record,finish,rfl⟩⟩
  · rw [r.memory]
    exact value.1
  · rw [r.memory]
    exact value.2

def traceBound : Nat :=
  capture.length + bodyCount + release.length

theorem Transcript.count (t : Transcript base s es) : es.length = traceBound := by
  obtain ⟨_,_,_,_,x,y,z,rfl⟩ := t.phases
  rw [List.length_append,List.length_append,x.record.event_count,y.count,z.record.event_count,traceBound]

structure SamePublic (s t : State) : Prop where
  sp : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  layout : locations s = locations t

theorem Transcript.public (a : Transcript base s es) (b : Transcript base t fs)
    (x : Entry base s) (y : Entry base t) (h : SamePublic s t) : es = fs := by
  obtain ⟨_,_,_,_,first,left,last,rfl⟩ := a.phases
  obtain ⟨_,_,_,_,first',right,last',rfl⟩ := b.phases
  rw [h.layout] at left
  exact congrArg₂ List.append
    (congrArg₂ List.append (first.public first' x y h.sp) (left.public right))
    (last.public last' x y h.sp h.link)

#print axioms serial
#print axioms Transcript.count
#print axioms Transcript.public

end Crypto.BlsMillerAdd.ARM64
