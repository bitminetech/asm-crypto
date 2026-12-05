import Proofs.BlsFp12CyclotomicSquare.ARMCode
import Proofs.ARM64.LinkedExecution
import Proofs.BlsFp2Mul.ARMTraceExact
import Proofs.BlsFp2MulNr.ARMEqual
import Proofs.BlsFp2Add.ARMEqual
import Proofs.BlsFp2Sub.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (routineImage call_state decodeAt)
open Crypto.ChaCha20.ARM64 (execute)

inductive Image where
  | wrapper | multiply | addition | subtract
  | nonresidue (image : BlsFp2MulNr.ARM64.Image)

def Image.program (base : Word) : Image → Arm64.Program
  | .wrapper => routineImage arm64Instructions base
  | .multiply => BlsFp2Mul.ARM64.image (base + BitVec.ofInt 64 arm64MulDelta)
  | .addition => BlsFp2Add.ARM64.program (base + BitVec.ofInt 64 arm64AddDelta)
  | .subtract => BlsFp2Sub.ARM64.program (base + BitVec.ofInt 64 arm64SubDelta)
  | .nonresidue image => BlsFp2MulNr.ARM64.Image.program image (base + BitVec.ofInt 64 arm64NrDelta)

def Image.ofCallee : Callee → Image
  | .multiply => .multiply
  | .add => .addition
  | .subtract => .subtract
  | .nonresidue => .nonresidue .wrapper

abbrev LinkedExecution (base : Word) := Crypto.ARM64.Linked.LinkedExecution (Image.program base)

section
attribute [local irreducible] Arm64.Program.fetch Arm64.Program.fetchMem

theorem lift_nonresidue {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : BlsFp2MulNr.ARM64.LinkedExecution (base + BitVec.ofInt 64 arm64NrDelta) s events t) :
    LinkedExecution base s events t := by
  induction run with
  | nil s running => exact .nil s running
  | @step s t op image events allowed running site fetched _ ih =>
    have next : Crypto.ARM64.Linked.Operation op := by
      cases allowed with
      | localStep ok => exact .localStep ok
      | call d => exact .call d
    have declared : (Image.program base (.nonresidue image)).fetch s.pc = some op := by
      simpa only [Image.program] using site
    have actual : (Image.program base (.nonresidue image)).fetchMem s.mem s.pc = some op := by
      simpa only [Image.program] using fetched
    exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := Image.program base)
      (routine := .nonresidue image) (op := op) next running declared actual ih

end

theorem fetched_call {base : Word} {s : Arm64.State} {offset : Nat} {d : Word}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64) (live : s.status = .Running)
    (loaded : (Image.program base .wrapper).CodeLoaded s.mem)
    (decode : decodeAt (routineImage arm64Instructions) offset = some (.bl d)) :
    LinkedExecution base s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (Image.program base .wrapper).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((Image.program base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [call_state]
    exact live
  exact .step (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

end Crypto.BlsFp12CyclotomicSquare.ARM64
