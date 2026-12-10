import Proofs.BlsG1UncompressEqual
import Lean.Util.CollectAxioms

set_option maxHeartbeats 4000000

namespace Expected.BlsG1Uncompress.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Uncompress Crypto.BlsG1Uncompress.ARM64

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
example (s : Arm64.State) : (input s).bytes = 48 := rfl
example (s : Arm64.State) : (output s).base = s.readReg64 .x1 := rfl
example (s : Arm64.State) : (output s).bytes = 144 := rfl
example (s : Arm64.State) : (frame s).bytes = 1440 := rfl
example (b : Crypto.BlsFpNeg.FieldElement) :
    reference b = (EthLib.Cryptography.Bls.G1.uncompress b).toOption.map encodePoint := rfl
example {base : Crypto.Baseline.Address} (c : ImageInvocation base) (out : Arm64.State) (h : AmbientResult c.toAmbient out) :
    out.readReg64 .x0 = (if (reference (inputBytes c.cpu)).isSome then 0 else 10) ∧
    out.pc = c.cpu.readReg64 .lr ∧ ModeledCPUABI c.cpu out ∧
    (∀ p, reference (inputBytes c.cpu) = some p → pointBytes c.cpu out = p) ∧
    (reference (inputBytes c.cpu) = none →
      ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.status, h.returned, h.abi, h.resultPoint, h.rejected⟩

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Uncompress.ARM64.image.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"

end Expected.BlsG1Uncompress.ARM64

namespace Expected.BlsG1Uncompress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.BlsG1Uncompress Crypto.BlsG1Uncompress.RISCV64

def specification : Crypto.HMACSHA256.BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ImageResult
  stepBound := fun _ => Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 33000
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

example : Stateless.Equal specification.requirements := image.equal
example (s : CPU) : (callerInput s).base = s.reg 10#5 := rfl
example (s : CPU) : (callerInput s).bytes = 48 := rfl
example (s : CPU) : (callerOutput s).base = s.reg 11#5 := rfl
example (s : CPU) : (callerOutput s).bytes = 144 := rfl
example (s : CPU) : (callerStack s).bytes = 1536 := rfl
example (b : Crypto.BlsFpNeg.FieldElement) :
    reference b = (EthLib.Cryptography.Bls.G1.uncompress b).toOption.map encodePoint := rfl

example {base : Addr} (c : Invocation base) (out : CPU) (h : ImageResult c out) :
    out.reg 10#5 = (if (reference (callerBytes c.cpu)).isSome then 0 else 10) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ p, reference (callerBytes c.cpu) = some p → readPoint out.mem (c.cpu.reg 11#5) = p) ∧
    (reference (callerBytes c.cpu) = none →
      ∀ p, (callerOutput c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.result.status, h.returned, h.result.stack, h.abi.saved, h.fixed 3#5 (.inl rfl), h.fixed 4#5 (.inr rfl),
    h.result.coordinates, h.rollback⟩

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Uncompress.RISCV64.image.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"

end Expected.BlsG1Uncompress.RISCV64

namespace Expected.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64
open Crypto.X86_64 (Environment Event ReportedAccess platformState)

def specification (fast : Bool) : Crypto.HMACSHA256.BorrowedNative where
  State := Cpu
  Event := Event
  Call := ImageInvocation fast
  Environment := fun {base} c => Environment (callerScope fast base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => callerScope fast base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c out => CallerResult c.cpu out ∧ platformState out = platformState c.cpu ∧
    ∀ p, (callerScope fast base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p
  stepBound := fun _ => 600000
  scheduled := fun {base} c env events out =>
    Crypto.X86_64.Linked.LinkedSchedule (completeFamily fast base) c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Crypto.X86_64.Linked.LinkedSchedule (completeFamily fast base) c.authority env 0 c.cpu events out ∧
    cost = (events.map profile).sum
  samePublic := fun a b => CallerPublic a.cpu b.cpu

example : Stateless.Equal (specification false).requirements := image.equal
example : Stateless.Equal (specification true).requirements := ADX.image.equal

example (s : Cpu) : (callerInput s).base = s.regs.get .rdi := rfl
example (s : Cpu) : (callerInput s).bytes = 48 := rfl
example (s : Cpu) : (callerOutput s).base = s.regs.get .rsi := rfl
example (s : Cpu) : (callerOutput s).bytes = 144 := rfl
example (s : Cpu) : (callerFrame s).bytes = 1368 := rfl

example (s out : Cpu) (h : CallerResult s out)
    (reject : (EthLib.Cryptography.Bls.G1.uncompress (callerEncoded s)).toOption = none) :
    out.regs.get .rax = 10#64 ∧ ∀ p, (callerOutput s).Contains p → out.mem.read p = s.mem.read p := by
  have result := h.value
  change (match (EthLib.Cryptography.Bls.G1.uncompress (callerEncoded s)).toOption.map
      Crypto.BlsG1Uncompress.encodePoint with
    | none => _
    | some _ => _) at result
  rw [reject] at result
  exact result

example (s out : Cpu) (h : CallerResult s out) :
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) ∧
    out.ms = none :=
  ⟨h.abi.returnPC, h.abi.stack, h.abi.saved, h.abi.live⟩

end Expected.BlsG1Uncompress.X86_64
