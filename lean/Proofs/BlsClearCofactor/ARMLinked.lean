import Proofs.BlsClearCofactor.ARMCalls
import Proofs.BlsG2MulNegX.ARMLinked
import Proofs.BlsG2Add.ARMLinked
import Proofs.BlsPsi.ARMLinked
import Proofs.BlsPsi2.ARMLinked
import Proofs.BlsG2Neg.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted decodeAt)
open Crypto.ARM64.Linked (Operation)

inductive Image where
  | wrapper
  | signed (routine : BlsG2MulNegX.ARM64.Image)
  | add (routine : BlsG2Add.ARM64.Image)
  | psi (routine : BlsPsi.ARM64.Image)
  | psi2 (routine : BlsPsi2.ARM64.Image)
  | neg (routine : BlsG2Neg.ARM64.Image)

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => Crypto.BlsClearCofactor.ARM64.program base
  | .signed routine => routine.program (target base .signed)
  | .add routine => routine.program (target base .add)
  | .psi routine => BlsPsi.ARM64.imageAt (target base .psi) routine
  | .psi2 routine => BlsPsi2.ARM64.imageAt (target base .psi2) routine
  | .neg routine => routine.program (target base .neg)

abbrev LinkedExecution (base : Word) :=
  Crypto.ARM64.Linked.LinkedExecution (fun image : Image => image.program base)

theorem lift_signed {base : Word} {start out : State} {events : List InstructionObservation}
    (path : BlsG2MulNegX.ARM64.LinkedExecution (target base .signed) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    exact @Crypto.ARM64.Linked.LinkedExecution.step Image (fun which => which.program base)
      before out instruction (.signed image) events allowed running site fetched ih

theorem lift_add {base : Word} {start out : State} {events : List InstructionObservation}
    (path : BlsG2Add.ARM64.LinkedExecution (target base .add) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    exact @Crypto.ARM64.Linked.LinkedExecution.step Image (fun which => which.program base)
      before out instruction (.add image) events allowed running site fetched ih

theorem lift_psi {base : Word} {start out : State} {events : List InstructionObservation}
    (path : Crypto.ARM64.Linked.LinkedExecution (BlsPsi.ARM64.imageAt (target base .psi)) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    exact @Crypto.ARM64.Linked.LinkedExecution.step Image (fun which => which.program base)
      before out instruction (.psi image) events allowed running site fetched ih

theorem lift_psi2 {base : Word} {start out : State} {events : List InstructionObservation}
    (path : Crypto.ARM64.Linked.LinkedExecution (BlsPsi2.ARM64.imageAt (target base .psi2)) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    exact @Crypto.ARM64.Linked.LinkedExecution.step Image (fun which => which.program base)
      before out instruction (.psi2 image) events allowed running site fetched ih

theorem lift_neg {base : Word} {start out : State} {events : List InstructionObservation}
    (path : BlsG2Neg.ARM64.LinkedExecution (target base .neg) start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched _ ih =>
    have ok : Operation instruction := by
      cases allowed with
      | localStep h => exact .localStep h
      | call n => exact .call n
    exact @Crypto.ARM64.Linked.LinkedExecution.step Image (fun which => which.program base)
      before out instruction (.neg image) events ok running site fetched ih

theorem lift_double {base : Word} {start out : State} {events : List InstructionObservation}
    (path : BlsG2Double.ARM64.LinkedExecution (target base .double) start events out) :
    LinkedExecution base start events out := by
  have eq : target base .double = BlsG2Add.ARM64.doubleBase (target base .add) := by
    unfold target BlsG2Add.ARM64.doubleBase
    rw [BitVec.add_assoc]
    rfl
  rw [eq] at path
  exact lift_add (BlsG2Add.ARM64.lift_child path)

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay (routine.program base) s ops events t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s events t :=
  Crypto.ARM64.Linked.replay_linked (routine := routine) path allowed

theorem fragment {base : BitVec 64} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine program off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem) (live : (runDecoded code s).status = .Running) :
    LinkedExecution base s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc loaded live
  exact ran.decoded_events ▸ replay_linked (routine := .wrapper) ran (checkStraightLine_permitted checked)

theorem site {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (checked : decodeAt program off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (loaded : (program base).CodeLoaded s.mem)
    (form : Operation op) (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution base s [instructionObservation op s] (execute op s) := by
  have fetched : (program base).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact checked
  exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := fun which : Image => which.program base) (routine := Image.wrapper) form live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded fetched) (.nil _ next)

end Crypto.BlsClearCofactor.ARM64
