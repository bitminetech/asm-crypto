import Proofs.Secp256k1PointAffine.Code
import Proofs.Secp256k1ModPow.ARMLinked
import Proofs.Poly1305.ARM64MacFragments

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage)

abbrev PowerImage := Crypto.Secp256k1.ModPow.ARM64.Image

def powerBase (base : Address) : Address := base + BitVec.ofNat 64 powerOffset

def multiplyBase (base : Address) : Address := base + BitVec.ofNat 64 multiplyOffset

def wrapperImage := routineImage PointAffineImage.ARM64.instructions

inductive Image where
  | wrapper
  | leaf (image : PowerImage)

def imageAt (base : Address) : Image → Program
  | .wrapper => wrapperImage base
  | .leaf sub => Crypto.Secp256k1.ModPow.ARM64.imageAt (powerBase base) sub

theorem linked_multiplier (base : Address) :
    imageAt base (.leaf .multiply) = Crypto.Ed25519.ScalarMul.ARM64.program (multiplyBase base) := by
  change Crypto.Ed25519.ScalarMul.ARM64.program
    (powerBase base + BitVec.ofNat 64 Crypto.Secp256k1.ModPow.ARM64.multiplierOffset) = _
  unfold powerBase multiplyBase
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, nested_offset]

theorem embed_power {base : Address} {s t : State} {events}
    (run : LinkedExecution (Crypto.Secp256k1.ModPow.ARM64.imageAt (powerBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.leaf image) obs
      form live declared fetched ih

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

end Crypto.Secp256k1.PointAffine.ARM64
