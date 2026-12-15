import Proofs.BlsFinalExponentiation.ARMCode
import Proofs.BlsFp12Inverse.ARMEqual
import Proofs.BlsFp12Conjugate.ARMEqual
import Proofs.BlsFp12MulStandard.ARMEqual
import Proofs.BlsFp12Frobenius.ARMEqual
import Proofs.BlsFp12CyclotomicPow.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.BlsFp12Conjugate (Word)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)
open Crypto.ARM64.Linked (Operation replay_linked)

open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.Baseline (Region)

def program := routineImage arm64Instructions

def inverseBase (base : Word) := base + BitVec.ofInt 64 arm64InverseDelta
def conjugateBase (base : Word) := base + BitVec.ofInt 64 arm64ConjugateDelta
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64MultiplyDelta
def frobeniusBase (base : Word) := base + BitVec.ofInt 64 arm64FrobeniusDelta
def powerBase (base : Word) := base + BitVec.ofInt 64 arm64PowerDelta

inductive Image where
  | wrapper
  | inverse (i : BlsFp12Inverse.ARM64.Image)
  | conjugate (i : BlsFp12Conjugate.ARM64.Image)
  | multiply (i : BlsFp12MulStandard.ARM64.Image)
  | frobenius (i : BlsFp12Frobenius.ARM64.Image)
  | power (i : BlsFp12CyclotomicPow.ARM64.Image)

def Image.program (base : Word) : Image → Arm64.Program
  | .wrapper => Crypto.BlsFinalExponentiation.ARM64.program base
  | .inverse i => BlsFp12Inverse.ARM64.imageAt (inverseBase base) i
  | .conjugate i => i.program (conjugateBase base)
  | .multiply i => BlsFp12MulStandard.ARM64.imageAt (multiplyBase base) i
  | .frobenius i => i.program (frobeniusBase base)
  | .power i => i.program (powerBase base)

def imageRegion (base : Word) : Image → Region
  | .wrapper => ⟨base, 376⟩
  | .inverse i => BlsFp12Inverse.ARM64.codeArea (inverseBase base) i
  | .conjugate .wrapper => BlsFp12Conjugate.ARM64.wrapperRegion (conjugateBase base)
  | .conjugate .callee => BlsFp12Conjugate.ARM64.calleeRegion (conjugateBase base)
  | .multiply i => BlsFp12MulStandard.ARM64.codeArea (multiplyBase base) i
  | .frobenius i => i.region (frobeniusBase base)
  | .power i => BlsFp12CyclotomicPow.ARM64.imageRegion (powerBase base) i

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

theorem lift_inverse {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution (BlsFp12Inverse.ARM64.imageAt (inverseBase base)) s events out) :
    LinkedExecution base s events out :=
  lift_image .inverse (fun _ => rfl) run

theorem lift_conjugate {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution (BlsFp12Conjugate.ARM64.linkedImage (conjugateBase base)) s events out) :
    LinkedExecution base s events out :=
  lift_image .conjugate (fun _ => rfl) run

theorem lift_multiply {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution (BlsFp12MulStandard.ARM64.imageAt (multiplyBase base)) s events out) :
    LinkedExecution base s events out :=
  lift_image .multiply (fun _ => rfl) run

theorem lift_power {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution (BlsFp12CyclotomicPow.ARM64.Image.program (powerBase base)) s events out) :
    LinkedExecution base s events out :=
  lift_image .power (fun _ => rfl) run

theorem lift_frobenius {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (run : BlsFp12Frobenius.ARM64.LinkedExecution (frobeniusBase base) s events out) :
    LinkedExecution base s events out := by
  induction run with
  | nil s live => exact .nil s live
  | @step s t op image obs allowed running declared fetched _ _ ih =>
    have ok : Operation op := by
      cases allowed with
      | localStep h => exact .localStep h
      | call d => exact .call d
    exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := Image.program base)
      (routine := Image.frobenius image) ok running (by exact declared) (by exact fetched) ih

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

def calleeBase (base : Word) (op : Op) : Word := base + BitVec.ofInt 64 op.arm64Delta

theorem call_target {base : Word} {s : Arm64.State} (site : Site) (off : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 off) :
    (execute (call site off) s).pc = calleeBase base site.op := by
  rw [call, Crypto.Poly1305.ARM64.call_state]
  change s.pc + BitVec.ofInt 64 (site.op.arm64Delta - off) = calleeBase base site.op
  rw [pc, calleeBase, BitVec.add_assoc,
    ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 2
  omega

end Crypto.BlsFinalExponentiation.ARM64
