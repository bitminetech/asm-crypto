import Proofs.ARM64.LinkedExecution
import Proofs.BlsFp12Conjugate.ARMPrepare
import Proofs.BlsFp6NegStandard.ARMEqual

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay localInstruction local_permissions local_accesses
  local_interleaving routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

/-- The two executable regions are bound by the signed direct-call displacement. -/
inductive Image where
  | wrapper | callee

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => routineImage arm64Instructions base
  | .callee => Crypto.BlsFp6NegStandard.ARM64.program (calleeAddr base)

abbrev linkedImage (base : Word) (routine : Image) := routine.program base

abbrev LinkedExecution (base : Word) := Crypto.ARM64.Linked.LinkedExecution (linkedImage base)

set_option maxRecDepth 12000 in
theorem fetched_call {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 196) (live : s.status = .Running)
    (loaded : (Image.wrapper.program base).CodeLoaded s.mem) :
    LinkedExecution base s [instructionObservation call s] (execute call s) := by
  have declared : (Image.wrapper.program base).fetch s.pc = some call := by
    have atSite : (s.pc - base).toNat = 196 := by
      rw [pc, address_delta]
      decide +kernel
    change (((Image.wrapper.program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    change Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) 196 = some call
    decide +kernel
  have after : (execute call s).status = .Running := by
    change (runDecoded [call] s).status = _
    exact (call_target base s pc).2.2.2.2.2.2.trans live
  exact .step (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

end Crypto.BlsFp12Conjugate.ARM64
