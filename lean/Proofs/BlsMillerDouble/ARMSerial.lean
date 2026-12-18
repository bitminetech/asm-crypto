import Proofs.BlsMillerDouble.ARMRecord
import Proofs.BlsMiller.ARMABI

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
namespace Crypto.BlsMillerDouble.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (ModeledCPUABI runDecoded)
open Crypto.BlsMiller (Inputs)
open Crypto.BlsMiller.ARM64 (Path Trace)
open Crypto.BlsG2Double (pointValue)
open Crypto.Poly1305 (Word)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

structure Transcript (base : Word) (s : State) (es : Trace) : Prop where
  phases : ∃ before front middle back,
    Start base s front ∧ Record base (locations s) 864 (captured s) (infinity (locations s) s.mem) middle ∧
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
    ∃ out es, Path false base s es out ∧ Outcome s out ∧ Transcript base s es := by
  obtain ⟨front,start⟩ := a.start
  have orig := start.cap.original a.ctx.bounds.space.toExtents
  obtain ⟨middle,before,run⟩ := body start.ready (orig.inputs inputs)
  have exit : Exit base s before :=
    ⟨start.ready.ctx.advance run.path (run.outside start.ready),run.live,run.pc,run.sp,
      run.saved start.ready (partition s)⟩
  obtain ⟨back,finish⟩ := exit.finish a start.cap
  have kept : RegisterFrame platform (captured s) before :=
    ⟨fun i h => run.frame.regs i (by simp [BlsFp6Mul.ARM64.keepPlatform,beq_iff_eq.mp h]),
      run.frame.vectors,run.frame.fpsr,run.frame.threadPointer⟩
  have frame := ((capture_frame s).trans kept).trans (release_frame before)
  have r := finish.effect
  have value := run.outputs start.ready (orig.inputs inputs)
  rw [orig.double] at value
  have record := run.record
  rw [orig.infinity] at record
  refine ⟨runDecoded release before,_,(start.path.append run.path).append finish.path,
    ⟨r.status,r.link,r.live,r.abi frame,?_,?_⟩,⟨before,front,middle,back,start,record,finish,rfl⟩⟩
  · rw [r.memory]
    exact value.1
  · rw [r.memory]
    exact value.2

def traceBound (s : State) : Nat :=
  capture.length + bodyCount (infinity (locations s) s.mem) + release.length

theorem Transcript.count (t : Transcript base s es) : es.length = traceBound s := by
  obtain ⟨_,_,_,_,x,y,z,rfl⟩ := t.phases
  rw [List.length_append,List.length_append,x.record.event_count,y.count,z.record.event_count,traceBound]

structure SamePublic (s t : State) : Prop where
  sp : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  layout : locations s = locations t
  route : infinity (locations s) s.mem = infinity (locations t) t.mem

theorem Transcript.public (a : Transcript base s es) (b : Transcript base t fs)
    (x : Entry base s) (y : Entry base t) (h : SamePublic s t) : es = fs := by
  obtain ⟨_,_,_,_,first,left,last,rfl⟩ := a.phases
  obtain ⟨_,_,_,_,first',right,last',rfl⟩ := b.phases
  rw [h.route,h.layout] at left
  exact congrArg₂ List.append
    (congrArg₂ List.append (first.public first' x y h.sp) (left.public right))
    (last.public last' x y h.sp h.link)

#print axioms serial
#print axioms Transcript.count
#print axioms Transcript.public

end Crypto.BlsMillerDouble.ARM64
