import Proofs.BlsFp12Inverse.ARMCode
import Proofs.BlsFp6Inverse.ARMInvocation
import Proofs.BlsFp6Mul.ARMTraceTail
import Proofs.BlsFp6MulV.ARMEqual
import Proofs.BlsFp6Neg.ARMEqual
import Proofs.BlsFp6Sub.ARMEqual

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage LinkedOperation)
open Crypto.BlsFp6Inverse.ARM64 (childBase)

inductive Image where
  | wrapper | negate | subtract
  | multiply (image : BlsFp6Mul.ARM64.Image)
  | rotate (image : BlsFp6MulV.ARM64.Image)
  | inverse (image : BlsFp6Inverse.ARM64.Image)

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply i => i.program (childBase base arm64MulDelta)
  | .subtract => BlsFp6Sub.ARM64.program (childBase base arm64SubDelta)
  | .rotate i => i.program (childBase base arm64RotateDelta)
  | .negate => BlsFp6Neg.ARM64.program (childBase base arm64NegDelta)
  | .inverse i => BlsFp6Inverse.ARM64.imageAt (childBase base arm64InverseDelta) i

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 192⟩
  | .multiply i => BlsFp6Mul.ARM64.imageRegion (childBase base arm64MulDelta) i
  | .subtract => BlsFp6Sub.ARM64.imageRegion (childBase base arm64SubDelta)
  | .rotate i => BlsFp6MulV.ARM64.imageRegion (childBase base arm64RotateDelta) i
  | .negate => BlsFp6Neg.ARM64.imageRegion (childBase base arm64NegDelta)
  | .inverse i => BlsFp6Inverse.ARM64.codeArea (childBase base arm64InverseDelta) i

private theorem operation_embed {op : Instr} (form : LinkedOperation op) :
    Crypto.ARM64.Linked.Operation op := by
  cases form
  · exact .localStep (by assumption)
  · exact .call _

theorem embed_multiply {base : Address} {s t : State} {events}
    (run : BlsFp6Mul.ARM64.LinkedExecution (childBase base arm64MulDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.multiply image) obs
      (operation_embed form) live declared fetched ih

theorem embed_rotate {base : Address} {s t : State} {events}
    (run : BlsFp6MulV.ARM64.LinkedExecution (childBase base arm64RotateDelta) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.rotate image) obs
      (operation_embed form) live declared fetched ih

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
