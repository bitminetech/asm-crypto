import Proofs.Poly1305.ARM64Linked
import Proofs.ARM64.LinkedExecution
import Proofs.BlsFp2SquareStandard.ARMCode
import Proofs.BlsFpMul.ARMStandardAmbient
import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFpSub.ARMStandardEqual

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.BlsFp2SquareStandard.Image
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay localInstruction local_permissions local_accesses
  local_interleaving routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

/-- The square wrapper and its three linked scalar routines. -/
inductive Image where
  | wrapper | subtract | addition | multiply

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => routineImage arm64Instructions base
  | .subtract => Crypto.BlsFpSub.ARM64.Standard.program (base + BitVec.ofInt 64 arm64SubDelta)
  | .addition => Crypto.BlsFpAdd.ARM64.Standard.program (base + BitVec.ofInt 64 arm64AddDelta)
  | .multiply => Crypto.BlsFpMul.ARM64.StandardPublic.program (base + BitVec.ofInt 64 arm64MulDelta)

abbrev Path (base : Word) := Crypto.ARM64.Linked.LinkedExecution (Image.program · base)

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State} {ops : List Arm64.Instr}
    {visited : List InstructionObservation} (run : Replay (routine.program base) s ops visited t)
    (allowed : ops.all localInstruction = true) : Path base s visited t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live site fetch _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (.localStep allowed.1) live site fetch (ih allowed.2)

private theorem fetched_call {base : Word} {s : Arm64.State} {site : Nat} {d : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site) (fits : site < 2 ^ 64) (live : s.status = .Running)
    (loaded : (Image.wrapper.program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) site = some (.bl d)) :
    Path base s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (Image.wrapper.program base).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = site := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((Image.wrapper.program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact .step (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

theorem linked_call {base : Word} {s : Arm64.State} (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 site.armOffset) (live : s.status = .Running)
    (loaded : (Image.wrapper.program base).CodeLoaded s.mem) :
    Path base s [instructionObservation (call site) s] (execute (call site) s) := by
  have fits : site.armOffset < 2 ^ 64 := by cases site <;> decide
  have decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) site.armOffset =
      some (call site) := by cases site <;> decide +kernel
  exact fetched_call pc fits live loaded decode

end Crypto.BlsFp2SquareStandard.ARM64
