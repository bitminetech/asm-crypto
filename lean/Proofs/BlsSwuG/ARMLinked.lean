import Proofs.BlsFp2AddStandard.ARMResources
import Proofs.BlsSwuG.ARMCode
import Proofs.BlsFp2AddStandard.ARMLinked
import Proofs.BlsFp2MulStandard.ARMInvocation
import Proofs.BlsFp6Mul.ARMAddSub

namespace Crypto.BlsSwuG.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage LinkedOperation)
abbrev AddImage := Crypto.BlsFp2AddStandard.ARM64.Segment

def childBase (base : Address) (offset : Int) : Address := base + BitVec.ofInt 64 offset

inductive Image where
  | wrapper | multiply | add (i : AddImage)

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply => Crypto.BlsFp2MulStandard.ARM64.image (childBase base arm64MulDelta)
  | .add i => Crypto.BlsFp2AddStandard.ARM64.program (childBase base arm64AddDelta) i

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 160⟩
  | .multiply => Crypto.BlsFp2MulStandard.ARM64.codeRegion (childBase base arm64MulDelta)
  | .add .wrapper => Crypto.BlsFp2AddStandard.ARM64.wrapperRegion (childBase base arm64AddDelta)
  | .add .scalar => Crypto.BlsFp2AddStandard.ARM64.scalarRegion (childBase base arm64AddDelta)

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

end Crypto.BlsSwuG.ARM64
