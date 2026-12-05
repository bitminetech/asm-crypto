import Proofs.BlsFp12CyclotomicSquare.ARMMultiply
import Proofs.BlsFp12CyclotomicSquare.ARMAddSubStage
import Proofs.BlsFp12CyclotomicSquare.ARMNonresidue
import Proofs.BlsFp12CyclotomicSquare.ARMContext
import Proofs.BlsFp6Mul.ARMChild

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform NonresidueAccess)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open EthLib.Cryptography.Bls (Fp2)

inductive ChildTrace (base : Word) (s t : Arm64.State) :
    Operation → List InstructionObservation → Prop where
  | multiply {a b : Operand} {events : List InstructionObservation} :
      Replay (Image.program base .multiply) s BlsFp2Mul.ARM64.code events t →
      ChildTrace base s t (.multiply a b) events
  | add {a b : Operand} {events : List InstructionObservation} :
      Replay (Image.program base .addition) s BlsFp2Add.ARM64.code events t →
      ChildTrace base s t (.add a b) events
  | subtract {a b : Operand} {events : List InstructionObservation} :
      Replay (Image.program base .subtract) s BlsFp2Sub.ARM64.code events t →
      ChildTrace base s t (.subtract a b) events
  | nonresidue {a : Operand} {trace : BlsFp2MulNr.ARM64.Trace} :
      NonresidueAccess s →
      BlsFp2MulNr.ARM64.Route (base + BitVec.ofInt 64 arm64NrDelta) s trace →
      ChildTrace base s t (.nonresidue a) (trace.events s)

structure ChildResult (base : Word) (initial s t : Arm64.State)
    (site : Site) (events : List InstructionObservation) : Prop where
  path : LinkedExecution base s events t
  trace : ChildTrace base s t site.operation events
  step : Step (layout initial) site s.mem t.mem
  ret : t.pc = s.readReg64 .lr
  live : t.status = .Running
  stack : t.sp = s.sp
  registers : RegisterFrame keepPlatform s t

theorem ChildResult.pointers {base : Word} {initial s t : Arm64.State} {site : Site}
    {events : List InstructionObservation}
    (h : ChildResult base initial s t site events) (p : Pointers initial s) : Pointers initial t :=
  ⟨(h.registers.regs 19#5 (by decide)).trans p.result,
    (h.registers.regs 20#5 (by decide)).trans p.input, h.stack.trans p.work⟩

structure ReducedInputs (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : (readFp2 m (op.first.address l)).canonical
  second : ∀ b, op.second = some b → (readFp2 m (b.address l)).canonical

theorem child_execution {base : Word} (c : Invocation base) {s : Arm64.State} (site : Site)
    (placed : Loaded base s) (ctx : Context base c.cpu s) (go : Located base c.cpu s site)
    (inputs : ReducedInputs (layout c.cpu) s.mem site.operation) :
    ∃ out events, ChildResult base c.cpu s out site events := by
  rcases site with ⟨d, op⟩
  cases op with
  | multiply a b =>
    obtain ⟨events, path, step, ret, live, abi, trace⟩ :=
      multiply_execution c d a b placed ctx go inputs.first (inputs.second b rfl)
    exact ⟨_, events, path, .multiply trace, step, ret, live, abi.stack,
      BlsFp6Mul.ARM64.ModeledCPUABI.register_frame abi⟩
  | add a b =>
    obtain ⟨events, path, step, ret, live, sp, registers, trace⟩ :=
      addition_execution c d a b placed ctx go inputs.first (inputs.second b rfl)
    exact ⟨_, events, path, .add trace, step, ret, live, sp, registers⟩
  | subtract a b =>
    obtain ⟨events, path, step, ret, live, sp, registers, trace⟩ :=
      subtraction_execution c d a b placed ctx go inputs.first (inputs.second b rfl)
    exact ⟨_, events, path, .subtract trace, step, ret, live, sp, registers⟩
  | nonresidue a =>
    obtain ⟨trace, route, path, step, ret, live, sp, registers⟩ :=
      nonresidue_execution c d a placed ctx go inputs.first
    obtain ⟨boundary, copy, returning, aligned, write⟩ := nonresidue_access c d a ctx go inputs.first
    exact ⟨_, trace.events s, path, .nonresidue ⟨boundary, copy, returning, aligned, write⟩ route,
      step, ret, live, sp, registers⟩

end Crypto.BlsFp12CyclotomicSquare.ARM64
