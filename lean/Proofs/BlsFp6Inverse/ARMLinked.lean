import Proofs.BlsFp6Inverse.ARMCode
import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFp2Square.ARMInvocation
import Proofs.BlsFp2MulNr.ARMLinked
import Proofs.BlsFp2Mul.ARMInvocation
import Proofs.BlsFp2Mul.ARMTrace
import Proofs.BlsFp2Sub.ARMEqual

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage LinkedOperation)
open Crypto.BlsFp2MulNr.ARM64 in
abbrev NonresidueImage := Image
open Crypto.BlsFp2Square.ARM64 in
abbrev SquareImage := Image
abbrev InverseImage := Crypto.BlsFp2Inverse.ARM64.Image

def childBase (base : Address) (offset : Int) : Address := base + BitVec.ofInt 64 offset

inductive Image where
  | wrapper | multiply | add | subtract
  | square (image : SquareImage)
  | nonresidue (image : NonresidueImage)
  | inverse (image : InverseImage)

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply => Crypto.BlsFp2Mul.ARM64.image (childBase base arm64MulDelta)
  | .add => Crypto.BlsFp2Add.ARM64.program (childBase base arm64AddDelta)
  | .subtract => Crypto.BlsFp2Sub.ARM64.program (childBase base arm64SubDelta)
  | .square i => i.program (childBase base arm64SquareDelta)
  | .nonresidue i => i.program (childBase base arm64NonresidueDelta)
  | .inverse i => Crypto.BlsFp2Inverse.ARM64.imageAt (childBase base arm64InverseDelta) i

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 396⟩
  | .multiply => Crypto.BlsFp2Mul.ARM64.codeRegion (childBase base arm64MulDelta)
  | .add => Crypto.BlsFp2Add.ARM64.imageRegion (childBase base arm64AddDelta)
  | .subtract => Crypto.BlsFp2Sub.ARM64.imageRegion (childBase base arm64SubDelta)
  | .square i => Crypto.BlsFp2Square.ARM64.imageRegion (childBase base arm64SquareDelta) i
  | .nonresidue i =>
      ⟨(i.program (childBase base arm64NonresidueDelta)).base,
        match i with | .wrapper => 136 | .subtract => 132 | .addition => 136⟩
  | .inverse i => Crypto.BlsFp2Inverse.ARM64.codeArea (childBase base arm64InverseDelta) i

private theorem operation_embed {op : Instr} (form : LinkedOperation op) :
    Crypto.ARM64.Linked.Operation op := by
  cases form
  · exact .localStep (by assumption)
  · exact .call _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem embed_square {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2Square.ARM64.LinkedExecution (childBase base arm64SquareDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.square image) obs
      (operation_embed form) live declared fetched ih

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem embed_nonresidue {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2MulNr.ARM64.LinkedExecution (childBase base arm64NonresidueDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.nonresidue image) obs
      (operation_embed form) live declared fetched ih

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
