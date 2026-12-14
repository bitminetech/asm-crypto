import Proofs.BlsG1AddAffine.ARMDoubleCall
import Proofs.BlsG1AddAffine.ARMLocalPath
import Proofs.BlsG1AddAffine.ARMReturn
import Proofs.BlsG1AddAffine.ARMUsePlan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp12Mul.ARM64 (view view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

private theorem double_point_view (sc : BorrowScope) (s : State) (p : Word) :
    pointValue (view sc s).mem p = pointValue s.mem p := by
  simp only [view_mem, pointValue, BlsFp2Mul.fieldValue, readWords_restricted]

private theorem double_source_view (sc : BorrowScope) (s : State) (p : Word) :
    readPoint (view sc s).mem p = readPoint s.mem p := by
  simp only [view_mem, readPoint, readWords_restricted]

private theorem double_keeps_saved {base : Word} (c : Invocation base)
    {s : State} (atCall : AtDouble base c.cpu s) (p : Word)
    (saved : (savedRegion c.cpu).Contains p) : ¬(nestedScope base s).exclusive p := by
  intro exclusive
  rcases exclusive with output | stack
  · rw [double_output atCall] at output
    exact c.stackOutput p ⟨saved_inside c p saved, output⟩
  · rw [double_stack atCall] at stack
    rw [saved_slice] at saved
    exact slices_disjoint _ 0 608 1232 96 c.stackValid (by decide)
      (by change _ ≤ 1328; decide) (by decide) (by decide) p ⟨stack,saved⟩

structure DoubleTrace (base : Word) (initial s out : State) (events : List InstructionObservation) : Prop where
  fragments :
    ∃ (args child tail : List InstructionObservation) (returned restricted : State) (call : BlsG1Double.Standard.ARM64.Invocation (doubleBase base)),
      args = Crypto.HMACSHA256.ARM64.decodedEvents doubleArgs s ++
        [instructionObservation doubleCall (doubleArguments s)] ∧
      AtDouble base initial (doubleEntered s) ∧
      call.cpu = view (nestedScope base (doubleEntered s)) (doubleEntered s) ∧
      BlsG1Double.Standard.ARM64.Transcript (doubleBase base) call.cpu restricted child ∧
      Replay (Image.wrapper.program base) returned [.b 512] tail out ∧
      returned.pc = base+452#64 ∧ returned.sp = s.sp ∧ events = (args ++ child) ++ tail

theorem emit_double {base : Word} (c : Invocation base) {s : State}
    (ready : AtWrapper base c.cpu s 440)
    (canonical : ∀ i, inputValue (layout c.cpu) s.mem false i < modulus)
    (saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p =
      (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96).cells p) :
    ∃ out events, LinkedExecution base s events out ∧ DoubleTrace base c.cpu s out events ∧ CanReturn c out ∧
      pointValue out.mem (layout c.cpu).destination =
        BlsG1Double.reference (readPoint s.mem (layout c.cpu).first) ∧
      ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
        out.mem.cells p = s.mem.cells p := by
  obtain ⟨prep, enter, atCall, seen⟩ := linked_double_call ready canonical
  let child := doubleInvocation c atCall
  obtain ⟨returned, childEvents, ran, restricted, trace, result, viewOut, outside⟩ :=
    double_path child (a := doubleEntered s) rfl
  have ret : returned.pc = base+452#64 := by
    have h := result.caller.returns.trans atCall.lr
    rw [viewOut] at h
    exact h
  have sp : returned.sp = (layout c.cpu).work := by
    have h := result.caller.stack.trans atCall.pointers.work
    rw [viewOut] at h
    exact h
  have live : returned.status = .Running := by
    have h := result.caller.live
    rw [viewOut] at h
    exact h
  have code : ImagesLoaded base returned := fun i => ran.keeps_code (atCall.loaded i)
  let out := runDecoded [.b 512] returned
  have jumping : out = returned.setPC (returned.pc+512#64) := rfl
  have pc : out.pc = base+964#64 := by
    rw [jumping]
    change returned.pc+512#64 = _
    rw [ret, BitVec.add_assoc]
    rfl
  obtain ⟨tail, tailReplay, jump⟩ := replay_local (off := 452) local_sites.2.2.2.2.2.2.2.1 ret code
    (show out.status = .Running from live)
  refine ⟨out, (prep ++ childEvents) ++ tail, (enter.append ran).append jump,
    ⟨prep,childEvents,tail,returned,restricted,child,seen,atCall,rfl,trace,tailReplay,ret,sp.trans ready.pointers.work.symm,rfl⟩,
    ⟨sp,pc,live,fun i => jump.keeps_code (code i),?_⟩,?_,?_⟩
  · intro p hit
    change returned.mem.cells p = _
    exact (outside p (double_keeps_saved c atCall p hit)).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) (double_entered_memory s)).trans (saved p hit))
  · have value := result.value
    rw [viewOut] at value
    -- The borrowed view restricts access, while the point bytes agree.
    change pointValue (view (nestedScope base (doubleEntered s)) returned).mem
      ((doubleEntered s).readReg64 .x1) =
        BlsG1Double.reference (readPoint (view (nestedScope base (doubleEntered s)) (doubleEntered s)).mem
          ((doubleEntered s).readReg64 .x0)) at value
    rw [double_point_view, double_source_view, atCall.dst, atCall.src, double_entered_memory] at value
    exact value
  · intro p stackAway outputAway
    change returned.mem.cells p = s.mem.cells p
    apply Eq.trans (b := (doubleEntered s).mem.cells p)
    · apply outside p
      intro wrote
      rcases wrote with dst | stack
      · rw [double_output atCall] at dst
        exact outputAway dst
      · rw [double_stack atCall] at stack
        exact stackAway (BlsFp12Conjugate.slice_inside _ 0 608 c.stackValid
          (by change _ ≤ 1328; decide) (by decide) p stack)
    · rw [double_entered_memory]

end Crypto.BlsG1AddAffine.ARM64
