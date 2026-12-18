import Proofs.BlsMillerAdd.X86Record
import Proofs.BlsMillerAdd.X86FrameTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg byteView_read64)
open Crypto.BlsG2Double.X86_64 (FeatureProfile wrapperEvents)
open Crypto.BlsMiller (Layout Inputs owned)
open Crypto.BlsMiller.X86_64 (Path)
open Crypto.BlsG2Double (pointValue)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

variable [FeatureProfile] {start other s t u : Cpu} {auth rights : Authority}
  {l : Layout} {own : Nat} {flag : Bool} {es fs : Trace}

structure Transcript (s : Cpu) (a : Authority) (es : Trace) : Prop where
  phases : ∃ before middle,
    (wrapperEvents capture s).length = capture.length ∧
    Record s a (locations s) (captured s) middle ∧
    Exit s a before ∧ (wrapperEvents release before).length = release.length ∧
    es = wrapperEvents capture s ++ middle ++ wrapperEvents release before

structure Outcome (s out : Cpu) : Prop where
  status : out.regs.get .rax = 0#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  line : pointValue (byteView out.mem) (locations s).line = (result (locations s) (byteView s.mem)).line
  point : pointValue (byteView out.mem) (locations s).t = (result (locations s) (byteView s.mem)).point

theorem Entry.capture_frame (e : Entry s auth) (p : Val) (away : ¬owned (locations s) 728 p) :
    (byteView (captured s).mem).cells p = (byteView s.mem).cells p := by
  have valid := (partition s).valid e.ctx.bounds.space.toExtents
  rw [saves_exact] at valid
  have dist := caller_outside_delta _ valid p
    (fun hit => away (.inr (.inr (e.saved _ hit))))
  have cap : Captured s (captured s) := capture_effect s e.live
  rw [cap.memory,← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry]
  have h := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p dist
  simp only [byteView,Arm64.Memory.ofFn,h]

theorem Entry.link_kept (e : Entry s auth)
    (outside : ∀ p, ¬owned (locations s) 728 p →
      (byteView u.mem).cells p = (byteView (captured s).mem).cells p) :
    u.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [byteView_read64,byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  have away : ¬owned (locations s) 728 (s.regs.get .rsp + BitVec.ofNat 64 j.val) :=
    fun h => e.ctx.bounds.linkFixed _ h
      (caller_region_contains_offset _ e.ctx.bounds.linkValid j.val j.isLt)
  exact (outside _ away).trans (e.capture_frame _ away)

theorem serial (a : Entry s auth) (inputs : Inputs (locations s) (byteView s.mem)) :
    ∃ out es, Path true s auth s es out ∧ Outcome s out ∧ Transcript s auth es ∧
      ∀ p, ¬owned (locations s) 728 p → out.mem.read p = s.mem.read p := by
  obtain ⟨first,ready,len⟩ := a.begin_path
  have cap : Captured s (captured s) := capture_effect s a.live
  have orig := cap.original a.ctx.bounds.space.toExtents
  obtain ⟨middle,before,run⟩ := body ready (orig.inputs inputs)
  have exit : Exit s auth before :=
    ⟨run.ctx,run.live,run.pc,run.sp,
      a.link_kept run.outside,run.saved⟩
  obtain ⟨last,r,len'⟩ := exit.finish a
  have value := run.outputs
  rw [orig.add rfl] at value
  have record := run.record
  refine ⟨execute release before,_,(first.append run.path).append last,
    ⟨r.status,r.link,r.live,r.stack,r.saved,?_,?_⟩,⟨before,middle,len,record,exit,len',rfl⟩,?_⟩
  · rw [r.memory]; exact value.1
  · rw [r.memory]; exact value.2
  · intro p no
    rw [r.memory]
    exact Crypto.BlsFp6Mul.X86_64.byte_from_cells
      ((run.outside p no).trans (a.capture_frame p no))

def traceBound (_s : Cpu) : Nat :=
  capture.length + bodyCount + release.length

theorem Transcript.count (t : Transcript s auth es) : es.length = traceBound s := by
  obtain ⟨_,_,x,y,_,z,rfl⟩ := t.phases
  rw [List.length_append,List.length_append,x,y.count,z,traceBound]

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  layout : locations s = locations t

theorem Transcript.public (a : Transcript s auth es) (b : Transcript t rights fs)
    (x : Entry s auth) (y : Entry t rights) (h : SamePublic s t) : es = fs := by
  obtain ⟨_,_,_,left,last,_,rfl⟩ := a.phases
  obtain ⟨_,_,_,right,last',_,rfl⟩ := b.phases
  rw [h.layout] at left
  rw [capture_public h.pc h.sp x.live y.live,left.public right h.pc,release_public
    (by rw [last.pc,last'.pc,h.pc]) (by rw [last.stack,last'.stack,h.layout]) last.live last'.live]

#print axioms Entry.capture_frame
#print axioms Entry.link_kept
#print axioms serial
#print axioms Transcript.count
#print axioms Transcript.public

end Crypto.BlsMillerAdd.X86_64
