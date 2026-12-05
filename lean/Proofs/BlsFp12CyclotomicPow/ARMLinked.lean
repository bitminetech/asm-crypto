import Proofs.BlsFp12CyclotomicPow.ARMInit
import Proofs.BlsFp12CyclotomicSquare.ARMEqual
import Proofs.BlsFp12Mul.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.BlsFp12Conjugate (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)
open Crypto.ARM64.Linked (Operation replay_linked)

def squareBase (base : Word) := base + BitVec.ofInt 64 arm64SquareDelta
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64MultiplyDelta

inductive Image where
  | wrapper
  | square (image : BlsFp12CyclotomicSquare.ARM64.Image)
  | multiply (image : BlsFp12Mul.ARM64.Image)

def Image.program (base : Word) : Image → Arm64.Program
  | .wrapper => Crypto.BlsFp12CyclotomicPow.ARM64.program base
  | .square i => BlsFp12CyclotomicSquare.ARM64.Image.program (squareBase base) i
  | .multiply i => BlsFp12Mul.ARM64.Image.program i (multiplyBase base)

abbrev LinkedExecution (base : Word) := Crypto.ARM64.Linked.LinkedExecution (Image.program base)

section
attribute [local irreducible] Arm64.Program.fetch Arm64.Program.fetchMem

private theorem lift_image {base : Word} {I : Type} {imageAt : I → Arm64.Program}
    (embed : I → Image) (placed : ∀ i, Image.program base (embed i) = imageAt i)
    {s out : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution imageAt s events out) :
    LinkedExecution base s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s t op image obs allowed running declared fetched _ ih =>
    exact .step (routine := embed image) allowed running
      (by rw [placed]; exact declared) (by rw [placed]; exact fetched) ih

theorem lift_square {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : BlsFp12CyclotomicSquare.ARM64.LinkedExecution (squareBase base) s events out) :
    LinkedExecution base s events out :=
  lift_image .square (fun _ => rfl) run

theorem lift_multiply {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : BlsFp12Mul.ARM64.LinkedExecution (multiplyBase base) s events out) :
    LinkedExecution base s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s t op image obs allowed running declared fetched _ ih =>
    cases allowed with
    | localStep checked =>
      exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := Image.program base)
        (routine := .multiply image) (.localStep checked) running
        (by simpa only [Image.program] using declared) (by simpa only [Image.program] using fetched) ih
    | call displacement =>
      exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := Image.program base)
        (routine := .multiply image) (.call displacement) running
        (by simpa only [Image.program] using declared) (by simpa only [Image.program] using fetched) ih

theorem wrapper_step {base : Word} {s : Arm64.State} {offset : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (decode : decodeAt program offset = some op) (allowed : Operation op)
    (after : (execute op s).status = .Running) :
    LinkedExecution base s [instructionObservation op s] (execute op s) := by
  have site : (program base).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    unfold Arm64.Program.fetch
    change (((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rwa [atSite]
  exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := Image.program base)
    (routine := .wrapper) allowed live (by simpa only [Image.program] using site)
    (by simpa only [Image.program] using loaded_fetch_of_fetch loaded site) (.nil _ after)

end

theorem square_target {base : Word} {s : Arm64.State} (pc : s.pc = base + BitVec.ofNat 64 arm64SquareOffset) :
    (execute squareCall s).pc = squareBase base := by
  rw [squareCall, Crypto.Poly1305.ARM64.call_state]
  change s.pc + BitVec.ofInt 64 (arm64SquareDelta - arm64SquareOffset) = squareBase base
  rw [pc, squareBase, BitVec.add_assoc]
  rfl

theorem multiply_target {base : Word} {s : Arm64.State} (pc : s.pc = base + BitVec.ofNat 64 arm64MultiplyOffset) :
    (execute multiplyCall s).pc = multiplyBase base := by
  rw [multiplyCall, Crypto.Poly1305.ARM64.call_state]
  change s.pc + BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyOffset) = multiplyBase base
  rw [pc, multiplyBase, BitVec.add_assoc]
  rfl

end Crypto.BlsFp12CyclotomicPow.ARM64
