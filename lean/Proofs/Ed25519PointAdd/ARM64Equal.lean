import Proofs.Ed25519PointAdd.ARM64Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  serial : SerialResult c out
  frame : ∀ p, (borrow base c.cpu).protected p → ¬(borrow base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem actual_result {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) :
    ∃ out events, LinkedSchedule (image base) env 0 c.cpu events out ∧ events.length ≤ 1695 ∧
      Result c out ∧ ∀ ev ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨small, serial, out, events, path, count, result, viewOut, cpu, cells, outside, owned⟩ :=
    actual_serial c env
  have v : CPUProjection small = CPUProjection out := by rw [viewOut, proportion, cpu]
  have regs (r : Reg) : out.readReg64 r = small.readReg64 r := by
    rw [← projection_read64 out, ← v, projection_read64]
  have sp : out.sp = c.cpu.sp := (congrArg State.sp v).symm.trans result.stack
  have saved (i : Fin 12) : out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) :=
    (regs _).trans ((result.saved i).trans (view_reg _ _ _))
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, sp, (congrArg State.vregs v).symm.trans result.abi.vectors,
      (congrArg State.fpsr v).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 v).symm.trans result.abi.threadPointer⟩
    funext i
    exact (regs _).trans ((congrFun result.abi.nonvolatile i).trans (view_reg _ _ _))
  have source : input c.clipped.cpu = input c.cpu := by
    unfold input
    change pointAt (view (borrow base c.cpu) c.cpu) (inputRegion (view (borrow base c.cpu) c.cpu)).base = _
    rw [viewInputRegion, viewPoint]
  have rightSource : rightInput c.clipped.cpu = rightInput c.cpu := by
    unfold rightInput
    change pointAt (view (borrow base c.cpu) c.cpu) (rightRegion (view (borrow base c.cpu) c.cpu)).base = _
    rw [viewRightRegion, viewPoint]
  have dest : output c.clipped.cpu small = output c.cpu out := by
    unfold output
    rw [show outputRegion c.clipped.cpu = outputRegion c.cpu from viewOutputRegion _ _, viewOut, viewPoint]
    apply Vector.ext
    intro j hj
    simp only [pointAt, Vector.getElem_ofFn]
    have inside := caller_region_contains_offset _ c.outputFits j hj
    exact congrArg UInt8.ofBitVec (by simp only [Arm64.Memory.read8, cells _ (.inr (.inr inside))])
  refine ⟨out, events, path, count, ⟨⟨?_, ?_, ?_, (regs _).trans result.status,
    (congrArg State.status v).symm.trans result.running, sp,
    (congrArg State.pc v).symm.trans (result.link.trans (view_reg _ _ _)), abi, saved⟩, ?_⟩, owned⟩
  · simpa only [source, rightSource, dest] using result.coordinates
  · simpa only [dest] using result.valid
  · simpa only [source, rightSource, dest] using result.affine
  · exact fun p held untouched => (cells p held).symm.trans (outside p untouched)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := fun {base} c => BorrowEnvironment (borrow base c.cpu) (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => 1695
  scheduled := fun {base} c env events out => LinkedSchedule (image base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (image base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace crypto_ed25519_point_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actual_result c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end crypto_ed25519_point_add
end Crypto.Ed25519.PointAdd.ARM64
