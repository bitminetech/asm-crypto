import Proofs.BlsPsi.ARMCode
import Proofs.BlsG2Affine.ARMEqual
import Proofs.BlsFp2MulStandard.ARMEqual
import Proofs.BlsFpNeg.ARM64StandardEqual
import Proofs.BlsFpNeg.ARM64Equal

namespace Crypto.BlsPsi.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def childBase (base : Address) (delta : Int) : Address := base + BitVec.ofInt 64 delta

def affineAt (base : Address) : Address := childBase base arm64AffineDelta
def multiplyAt (base : Address) : Address := childBase base arm64MulDelta
def negateAt (base : Address) : Address := childBase base arm64NegDelta

inductive Image where
  | wrapper
  | affine (routine : Crypto.BlsG2Affine.ARM64.Image)
  | multiply
  | negate

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .affine tag => Crypto.BlsG2Affine.ARM64.imageAt (affineAt base) tag
  | .multiply => Crypto.BlsFp2MulStandard.ARM64.image (multiplyAt base)
  | .negate => Crypto.BlsFpNeg.ARM64.Standard.Actual.image (negateAt base)

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 4 * arm64Instructions.length⟩
  | .affine tag => Crypto.BlsG2Affine.ARM64.codeArea (affineAt base) tag
  | .multiply => Crypto.BlsFp2MulStandard.ARM64.codeRegion (multiplyAt base)
  | .negate => Crypto.BlsFpNeg.ARM64.Standard.Actual.imageRegion (negateAt base)

theorem embed_affine {base : Address} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsG2Affine.ARM64.imageAt (affineAt base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.affine image) obs
      form live declared fetched ih

theorem embed_multiply {base : Address} {s t : State} {events}
    (run : Replay (Crypto.BlsFp2MulStandard.ARM64.image (multiplyAt base)) s
      Crypto.BlsFp2MulStandard.ARM64.code events t) : LinkedExecution (imageAt base) s events t :=
  replay_linked (routine := Image.multiply) run Crypto.BlsFp2MulStandard.ARM64.allowedCode

theorem embed_negation {base : Address} {s t : State} {events}
    (run : Replay (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (negateAt base)) s
      Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode events t) : LinkedExecution (imageAt base) s events t := by
  have allowed : Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
    decide +kernel
  exact replay_linked (routine := Image.negate) run allowed

theorem linked_call {base : Address} {s : State} {offset : Nat} {d : Address}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) offset = some (.bl d)) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (imageAt base .wrapper).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact .step (routine := .wrapper) (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

end Crypto.BlsPsi.ARM64
