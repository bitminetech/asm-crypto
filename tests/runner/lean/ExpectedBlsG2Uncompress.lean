import Proofs.BlsG2Uncompress.ARMImageEqual
import Lean.Util.CollectAxioms

set_option maxHeartbeats 4000000

namespace Expected.BlsG2Uncompress.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Uncompress Crypto.BlsG2Uncompress.ARM64

def specification : Crypto.HMACSHA256.BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := ImageInvocation
  Environment := fun {base} c => BorrowEnvironment (scope base c.cpu) (fun _ => True)
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := fun c out => AmbientResult c.toAmbient out
  stepBound := fun _ => pairedBound
  scheduled := fun {base} c env events out =>
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

example : Stateless.Equal specification.requirements := image.equal

example (s : Arm64.State) : (input s).base = s.readReg64 .x0 := rfl
example (s : Arm64.State) : (input s).bytes = 96 := rfl
example (s : Arm64.State) : (output s).base = s.readReg64 .x1 := rfl
example (s : Arm64.State) : (output s).bytes = 288 := rfl
example (s : Arm64.State) : (frame s).bytes = 1824 := rfl
example (b : Vector UInt8 96) :
    reference b = (EthLib.Cryptography.Bls.G2.uncompress b).toOption.map encodePoint := rfl
example {base : Crypto.Baseline.Address} (c : ImageInvocation base) (out : Arm64.State) (h : AmbientResult c.toAmbient out) :
    out.readReg64 .x0 = (if (reference (inputBytes c.cpu)).isSome then 0 else 10) ∧
    out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
    (∀ p, reference (inputBytes c.cpu) = some p → pointBytes c.cpu out = p) ∧
    (reference (inputBytes c.cpu) = none →
      ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.status, h.returned, h.abi, h.resultPoint, h.rejected⟩

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG2Uncompress.ARM64.image.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"

end Expected.BlsG2Uncompress.ARM64
