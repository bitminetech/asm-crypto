import Proofs.BlsFp12Inverse.ARMCode
import Proofs.BlsFp6Inverse.ARMInvocation
import Proofs.BlsFp6MulStandard.ARMInvocation
import Proofs.BlsFp6MulVStandard.ARMEqual
import Proofs.BlsFp6NegStandard.ARMEqual
import Proofs.BlsFp6SubStandard.ARMEqual

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage LinkedOperation)
open Crypto.BlsFp6Inverse.ARM64 (childBase)

inductive Image where
  | wrapper | negate
  | subtract (i : BlsFp6SubStandard.ARM64.Segment)
  | multiply (i : BlsFp6MulStandard.ARM64.Image)
  | rotate (i : BlsFp6MulVStandard.ARM64.SegmentId)
  | inverse (i : BlsFp6Inverse.ARM64.Image)

def subBase (base : Address) := childBase base arm64SubDelta
def negBase (base : Address) := childBase base arm64NegDelta
def rotateBase (base : Address) := childBase base arm64RotateDelta
def rotateChild (base : Address) :=
  childBase (rotateBase base) BlsFp6MulVStandard.Image.arm64CalleeDelta

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply i => BlsFp6MulStandard.ARM64.imageAt (childBase base arm64MulDelta) i
  | .subtract i => BlsFp6SubStandard.ARM64.program (subBase base) i
  | .rotate i => BlsFp6MulVStandard.ARM64.family (rotateBase base) i
  | .negate => BlsFp6NegStandard.ARM64.program (negBase base)
  | .inverse i => BlsFp6Inverse.ARM64.imageAt (childBase base arm64InverseDelta) i

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 192⟩
  | .multiply i => BlsFp6MulStandard.ARM64.codeArea (childBase base arm64MulDelta) i
  | .subtract .wrapper => BlsFp6SubStandard.ARM64.wrapperRegion (subBase base)
  | .subtract (.child .wrapper) => BlsFp6SubStandard.ARM64.childRegion (subBase base)
  | .subtract (.child .scalar) => BlsFp6SubStandard.ARM64.scalarRegion (subBase base)
  | .rotate .wrapper => ⟨rotateBase base, 252⟩
  | .rotate (.fp2 .wrapper) => BlsFp2MulNrStandard.ARM64.wrapperRegion (rotateChild base)
  | .rotate (.fp2 .add) => BlsFp2MulNrStandard.ARM64.scalarRegion (rotateChild base) true
  | .rotate (.fp2 .sub) => BlsFp2MulNrStandard.ARM64.scalarRegion (rotateChild base) false
  | .negate => BlsFp6NegStandard.ARM64.imageRegion (negBase base)
  | .inverse i => BlsFp6Inverse.ARM64.codeArea (childBase base arm64InverseDelta) i

theorem embed_multiply {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsFp6MulStandard.ARM64.imageAt (childBase base arm64MulDelta)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.multiply image) obs
      form live declared fetched ih

theorem embed_rotate {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsFp6MulVStandard.ARM64.family (rotateBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.rotate image) obs
      form live declared fetched ih

theorem embed_subtract {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsFp6SubStandard.ARM64.program (subBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.subtract image) obs
      form live declared fetched ih

theorem embed_inverse {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsFp6Inverse.ARM64.imageAt (childBase base arm64InverseDelta)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.inverse image) obs
      form live declared fetched ih

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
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

end Crypto.BlsFp12Inverse.ARM64
