import Proofs.HKDFSHA256.ARM64ExpandProfileSerial
import Proofs.HMACSHA256.ARM64EntryKeySchedule

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

inductive ExpandScheduled (fast : Bool) (os : System) (base : Addr) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | localSteps {tick s out trace}
      (run : RoutineScheduledSteps (expandProgram base) env tick s trace out) :
      ExpandScheduled fast os base env tick s trace out
  | keyCall {tick s out trace}
      (run : EntryKeyScheduled fast os (expandProfileKeyBase base) env tick s trace out) :
      ExpandScheduled fast os base env tick s trace out
  | finishCall {tick s out trace}
      (run : FinishScheduledSteps fast os (expandProfileFinishBase base) env tick s trace out) :
      ExpandScheduled fast os base env tick s trace out
  | append {tick s mid out left right}
      (first : ExpandScheduled fast os base env tick s left mid)
      (last : ExpandScheduled fast os base env (tick + left.length) mid right out) :
      ExpandScheduled fast os base env tick s (left ++ right) out

theorem ProfileExpandPath.running_start {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out) (endLive : out.cpu.status = .Running) :
    s.cpu.status = .Running := by
  induction path with
  | localSteps path _ =>
    cases path with
    | nil => exact endLive
    | step _ live => exact live
  | keyCall caller => exact caller.live
  | finishCall caller => exact caller.live
  | append _ _ a b => exact a (b endLive)

private theorem scoped_after_frame {scope : BorrowScope} {m n : Arm64.Memory}
    (initial : ScopedPermissions scope m)
    (frame : ∀ p, ¬ scope.exclusive p → n.cells p = m.cells p) : ScopedPermissions scope n := by
  refine ⟨?_, ?_, ?_⟩
  · intro p readable
    by_cases held : scope.exclusive p
    · exact .inr held
    · exact initial.read p (by simpa only [Arm64.Memory.perm, frame p held] using readable)
  · intro p execute
    by_cases held : scope.exclusive p
    · exact .inr held
    · exact initial.execute p (by simpa only [Arm64.Memory.perm, frame p held] using execute)
  · intro p writable
    by_contra notHeld
    exact notHeld (initial.write p (by simpa only [Arm64.Memory.perm, frame p notHeld] using writable))

theorem ProfileExpandPath.scoped {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out) (grants : ScopedPermissions scope s.cpu.mem) :
    ScopedPermissions scope out.cpu.mem := by
  induction path with
  | localSteps local_ _ => exact local_.finish_scoped grants
  | keyCall _ _ _ _ _ frame _ => exact scoped_after_frame grants frame
  | finishCall _ _ _ _ _ _ _ frame _ => exact scoped_after_frame grants frame
  | append _ _ first last => exact last (first grants)

theorem ProfileExpandPath.owned {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out)
    (grants : ScopedPermissions scope s.cpu.mem) (live : out.cpu.status = .Running) :
    ∀ e ∈ trace, CallAccess scope (observedAccessEvent e) := by
  induction path with
  | localSteps local_ _ => exact local_.finish_owned grants live
  | keyCall _ _ _ _ owns _ _ => exact owns
  | finishCall _ _ _ _ _ _ owns _ _ => exact owns
  | append first last firstIH lastIH =>
    intro e present
    rcases List.mem_append.mp present with front | back
    · exact firstIH grants (last.running_start live) e front
    · exact lastIH (first.scoped grants) live e back

theorem ProfileExpandPath.schedule {fast os base authority scope s out trace}
    (path : ProfileExpandPath fast os base authority scope s trace out)
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e)) (live : out.cpu.status = .Running)
    (code : ∀ i < (program (expandProfileSHA fast os base)).code.length,
      scope.protected (expandProfileSHA fast os base + BitVec.ofNat 64 i))
    (tick : Nat) (actual : Arm64.State) (cpu : CPUProjection s.cpu = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.cpu.mem actual.mem) :
    ∃ result, ExpandScheduled fast os base env tick actual trace result ∧
      CPUProjection out.cpu = CPUProjection result ∧ SameCellsOn scope.protected out.cpu.mem result.mem := by
  induction path generalizing actual tick with
  | localSteps path _ =>
    obtain ⟨out, steps, cpu, cells⟩ := path.schedule env owned live tick actual cpu cells
    exact ⟨out, .localSteps steps, cpu, cells⟩
  | keyCall _ path _ _ _ _ _ =>
    obtain ⟨out, steps, cpu, cells⟩ := path.schedule env owned live code tick actual cpu cells
    exact ⟨out, .keyCall steps, cpu, cells⟩
  | finishCall _ _ _ path _ _ _ _ _ =>
    have atSHA : ∀ i < (program (Crypto.HMACSHA256.FinishProfile.armSHATarget os fast
          (expandProfileFinishBase base))).code.length,
        scope.protected (Crypto.HMACSHA256.FinishProfile.armSHATarget os fast
          (expandProfileFinishBase base) + BitVec.ofNat 64 i) := by
      rw [expand_profile_shared_sha]
      exact code
    obtain ⟨out, steps, cpu, cells⟩ := path.schedule env owned live atSHA tick actual cpu cells
    exact ⟨out, .finishCall steps, cpu, cells⟩
  | @append start mid out left right front back frontIH backIH =>
    obtain ⟨middle, first, regs, memory⟩ := frontIH (fun e h => owned e (List.mem_append_left _ h))
      (back.running_start live) tick actual cpu cells
    obtain ⟨result, last, resultCPU, resultMemory⟩ := backIH (fun e h => owned e (List.mem_append_right _ h))
      live (tick + left.length) middle regs memory
    exact ⟨result, .append first last, resultCPU, resultMemory⟩

end Crypto.HKDFSHA256.ARM64
