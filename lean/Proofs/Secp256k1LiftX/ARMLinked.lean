import Proofs.Secp256k1LiftX.ARMLayout
import Proofs.Secp256k1PointAdd.ARMField
import Proofs.Secp256k1ModPow.ARMLinked
import Proofs.Poly1305.ARM64MacFragments

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage)


open Crypto.P256.PointLoad.ARM64 (FieldOp)
open LiftXImage.ARM64 (powTarget mulTarget addTarget subTarget)

def powerBase (base : Address) : Address := base + BitVec.ofNat 64 powTarget

def fieldBase (base : Address) : FieldOp → Address
  | .mul => powerBase base + BitVec.ofNat 64 Crypto.Secp256k1.ModPow.ARM64.multiplierOffset
  | .add => base + BitVec.ofNat 64 addTarget
  | .sub => base + BitVec.ofNat 64 subTarget

theorem linked_multiplier (base : Address) : fieldBase base .mul = base + BitVec.ofNat 64 mulTarget := by
  simp only [fieldBase,powerBase,BitVec.add_assoc,← BitVec.ofNat_add,nested_offset]

def wrapperImage := routineImage LiftXImage.ARM64.instructions

inductive Image where
  | wrapper
  | field (op : FieldOp)
  | power

def imageAt (base : Address) : Image → Program
  | .wrapper => wrapperImage base
  | .power => Crypto.Secp256k1.ModPow.ARM64.exponentImage (powerBase base)
  | .field .mul => Crypto.Ed25519.ScalarMul.ARM64.program (fieldBase base .mul)
  | .field .add => Crypto.Ed25519.ScalarAdd.ARM64.program (fieldBase base .add)
  | .field .sub => Crypto.Secp256k1.ModSub.ARM64.program (fieldBase base .sub)

theorem embed_power {base : Address} {s t : State} {events}
    (run : LinkedExecution (Crypto.Secp256k1.ModPow.ARM64.imageAt (powerBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    cases image with
    | exponentiate => exact @LinkedExecution.step Image (imageAt base) before after op .power obs form live declared fetched ih
    | multiply => exact @LinkedExecution.step Image (imageAt base) before after op (.field .mul) obs form live declared fetched ih

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem linked_call {base : Address} {s : State} {offset : Nat} {delta : Address}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt wrapperImage offset = some (.bl delta)) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl delta) s] (execute (.bl delta) s) := by
  have declared : (imageAt base .wrapper).fetch s.pc = some (.bl delta) := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl delta) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact .step (routine := .wrapper) (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

end Crypto.Secp256k1.LiftX.ARM64
