import Proofs.ARM64.LinkedExecution
import Proofs.BlsG1AddAffine.ARMCode
import Proofs.BlsG1Double.ARMStandardLinked
import Proofs.BlsFpMul.ARMStandardEqual
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFpSub.ARMStandardEqual

namespace Crypto.BlsG1AddAffine.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay localInstruction local_permissions local_accesses
  local_interleaving routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

/-- The G1 doubling wrapper and its three linked field routines. -/
inductive Image where
  | wrapper | add | sub | mul | double

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => Crypto.BlsG1AddAffine.ARM64.program base
  | .double => (routineImage Crypto.BlsG1Double.StandardImage.arm64Instructions) (base + BitVec.ofInt 64 arm64DoubleDelta)
  | .add => Crypto.BlsFpAdd.ARM64.Standard.program (base + BitVec.ofInt 64 arm64AddDelta)
  | .sub => Crypto.BlsFpSub.ARM64.Standard.program (base + BitVec.ofInt 64 arm64SubDelta)
  | .mul => Crypto.BlsFpMul.ARM64.StandardPublic.program (base + BitVec.ofInt 64 arm64MulDelta)

abbrev LinkedExecution (base : Word) := Crypto.ARM64.Linked.LinkedExecution (fun r : Image => r.program base)
abbrev LinkedSchedule (base : Word) {scope : BorrowScope} :=
  Crypto.ARM64.Linked.LinkedSchedule (fun r : Image => r.program base) (scope := scope)

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State} {ops : List Arm64.Instr}
    {visited : List InstructionObservation} (run : Replay (routine.program base) s ops visited t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s visited t :=
  Crypto.ARM64.Linked.replay_linked (routine := routine) run allowed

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
  exact Crypto.ARM64.Linked.LinkedExecution.step (routine := Image.wrapper) (.call _) live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ after)

theorem linked_call {base : Word} {s : Arm64.State} {stage : Stage} {offset : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (bounded : offset < 2^64)
    (live : s.status = .Running) (loaded : (Image.wrapper.program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt program offset = some (fieldCall stage offset)) :
    LinkedExecution base s [instructionObservation (fieldCall stage offset) s] (execute (fieldCall stage offset) s) := by
  exact fetched_call pc bounded live loaded decode

end Crypto.BlsG1AddAffine.ARM64
