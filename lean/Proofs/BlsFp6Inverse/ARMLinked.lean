import Proofs.BlsFp2AddStandard.ARMResources
import Proofs.BlsFp2SubStandard.ARMResources
import Proofs.BlsFp2MulNrStandard.ARMResources
import Proofs.BlsFp6Inverse.ARMCode
import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFp2SquareStandard.ARMInvocation
import Proofs.BlsFp2MulNrStandard.ARMLinked
import Proofs.BlsFp2AddStandard.ARMLinked
import Proofs.BlsFp2SubStandard.ARMLinked
import Proofs.BlsFp2MulStandard.ARMInvocation
import Proofs.BlsFp6Mul.ARMAddSub

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage LinkedOperation)
abbrev SquareImage := Crypto.BlsFp2SquareStandard.ARM64.Image
abbrev NonresidueImage := Crypto.BlsFp2MulNrStandard.ARM64.Segment
abbrev AddImage := Crypto.BlsFp2AddStandard.ARM64.Segment
abbrev SubImage := Crypto.BlsFp2SubStandard.ARM64.Segment
abbrev InverseImage := Crypto.BlsFp2Inverse.ARM64.Image

def childBase (base : Address) (offset : Int) : Address := base + BitVec.ofInt 64 offset

inductive Image where
  | wrapper | multiply | add (i : AddImage) | subtract (i : SubImage)
  | square (image : SquareImage)
  | nonresidue (image : NonresidueImage)
  | inverse (image : InverseImage)

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply => Crypto.BlsFp2MulStandard.ARM64.image (childBase base arm64MulDelta)
  | .add i => Crypto.BlsFp2AddStandard.ARM64.program (childBase base arm64AddDelta) i
  | .subtract i => Crypto.BlsFp2SubStandard.ARM64.program (childBase base arm64SubDelta) i
  | .square i => i.program (childBase base arm64SquareDelta)
  | .nonresidue i => Crypto.BlsFp2MulNrStandard.ARM64.program (childBase base arm64NonresidueDelta) i
  | .inverse i => Crypto.BlsFp2Inverse.ARM64.imageAt (childBase base arm64InverseDelta) i

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 396⟩
  | .multiply => Crypto.BlsFp2MulStandard.ARM64.codeRegion (childBase base arm64MulDelta)
  | .add .wrapper => Crypto.BlsFp2AddStandard.ARM64.wrapperRegion (childBase base arm64AddDelta)
  | .add .scalar => Crypto.BlsFp2AddStandard.ARM64.scalarRegion (childBase base arm64AddDelta)
  | .subtract .wrapper => Crypto.BlsFp2SubStandard.ARM64.wrapperRegion (childBase base arm64SubDelta)
  | .subtract .scalar => Crypto.BlsFp2SubStandard.ARM64.scalarRegion (childBase base arm64SubDelta)
  | .square i => Crypto.BlsFp2SquareStandard.ARM64.imageRegion (childBase base arm64SquareDelta) i
  | .nonresidue .wrapper => Crypto.BlsFp2MulNrStandard.ARM64.wrapperRegion (childBase base arm64NonresidueDelta)
  | .nonresidue .add => Crypto.BlsFp2MulNrStandard.ARM64.scalarRegion (childBase base arm64NonresidueDelta) true
  | .nonresidue .sub => Crypto.BlsFp2MulNrStandard.ARM64.scalarRegion (childBase base arm64NonresidueDelta) false
  | .inverse i => Crypto.BlsFp2Inverse.ARM64.codeArea (childBase base arm64InverseDelta) i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem embed_inverse {base : Address} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsFp2Inverse.ARM64.imageAt (childBase base arm64InverseDelta)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.inverse image) obs
      form live declared fetched ih

theorem embed_nonresidue {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2MulNrStandard.ARM64.Path (childBase base arm64NonresidueDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.nonresidue image) obs
      form live declared fetched ih

theorem embed_square {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2SquareStandard.ARM64.Path (childBase base arm64SquareDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.square image) obs
      form live declared fetched ih

theorem embed_subtract {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2SubStandard.ARM64.Path (childBase base arm64SubDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.subtract image) obs
      form live declared fetched ih

theorem embed_add {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2AddStandard.ARM64.Path (childBase base arm64AddDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.add image) obs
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

end Crypto.BlsFp6Inverse.ARM64
