import Proofs.ARM64.LinkedExecution
import Proofs.BlsG2Add.ARMCode
import Proofs.BlsG2Double.ARMLinked
import Proofs.BlsFp2Mul.ARMTrace
import Proofs.BlsFp2Square.ARMLinked
import Proofs.BlsFp2Add.ARMEqual
import Proofs.BlsFp2Sub.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Add.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_permissions local_accesses
  local_interleaving routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

open Crypto.BlsG2Double (Callee)
open Crypto.BlsG2Double.ARM64 (selectBack)

/-- Wrapper code and the complete range of code images used by the G2 doubling child. -/
inductive Image where
  | wrapper
  | child (routine : BlsG2Double.ARM64.Image)

def doubleBase (base : Word) : Word := base + BitVec.ofInt 64 arm64DoubleDelta

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => Crypto.BlsG2Add.ARM64.program base
  | .child routine => routine.program (doubleBase base)

def Image.ofCallee (callee : Callee) : Image := .child (BlsG2Double.ARM64.Image.ofCallee callee)

theorem callee_location (base : Word) (callee : Callee) :
    doubleBase base + BitVec.ofInt 64 (BlsG2Double.ARM64.Callee.delta callee) =
      base + BitVec.ofInt 64 (delta callee) := by
  unfold doubleBase
  rw [BitVec.add_assoc]
  congr 1
  cases callee <;> decide +kernel

abbrev LinkedExecution (base : Word) :=
  Crypto.ARM64.Linked.LinkedExecution (fun image : Image => image.program base)

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay (routine.program base) s ops events t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s events t :=
  Crypto.ARM64.Linked.replay_linked (routine := routine) path allowed

private theorem childLoopNoAccess (state : Arm64.State) : dataAccesses selectBack state = [] := by
  simp [selectBack,dataAccesses]

private theorem childLoopProjects (state : Arm64.State) :
    CPUProjection (execute selectBack state) = execute selectBack (CPUProjection state) := by
  rw [BlsG2Double.ARM64.loop_execute,BlsG2Double.ARM64.loop_execute,projection_read64]
  split <;> cases state <;> rfl

private theorem globals_at_pc (state : Arm64.State) (pc : Word) :
    GlobalTail (state.setPC pc) = GlobalTail state := by
  cases state
  rfl

private theorem childLoopGlobals (state : Arm64.State) :
    GlobalTail (execute selectBack state) = GlobalTail state := by
  rw [BlsG2Double.ARM64.loop_execute]
  split
  · exact globals_at_pc state _
  · exact globals_at_pc state _

private theorem childLoopForm : Crypto.ARM64.Linked.PureOperation selectBack :=
  ⟨childLoopNoAccess,BlsG2Double.ARM64.loop_memory,childLoopProjects,childLoopGlobals⟩

theorem lift_child {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : BlsG2Double.ARM64.LinkedExecution (doubleBase base) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    have admissible : Crypto.ARM64.Linked.Operation instruction := by
      cases allowed with
      | localStep valid => exact .localStep valid
      | call displacement => exact .call displacement
      | pure effect => exact .pure effect
      | selectLoop => exact .pure childLoopForm
    refine Crypto.ARM64.Linked.LinkedExecution.step
      (imageAt := fun which : Image => which.program base) (routine := .child image)
      admissible running ?_ ?_ ih
    · exact site
    · exact fetched

theorem fetched_call {base : Word} {s : Arm64.State} {site : Nat} {d : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site) (fits : site < 2 ^ 64) (live : s.status = .Running)
    (loaded : (Image.wrapper.program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) site = some (.bl d)) :
    LinkedExecution base s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (Image.wrapper.program base).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = site := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((Image.wrapper.program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact Crypto.ARM64.Linked.LinkedExecution.step
    (imageAt := fun image : Image => image.program base) (routine := .wrapper)
    (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

theorem linked_call {base : Word} {s : Arm64.State} {stage : Stage} {offset : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (bounded : offset < 2^64)
    (live : s.status = .Running) (loaded : (Image.wrapper.program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt program offset = some (call stage offset)) :
    LinkedExecution base s [instructionObservation (call stage offset) s] (execute (call stage offset) s) := by
  exact fetched_call pc bounded live loaded decode

end Crypto.BlsG2Add.ARM64
