import Proofs.BlsFp6Mul.ARMAddSubStage
import Proofs.BlsFp6Mul.ARMMultiply
import Proofs.BlsFp6Mul.ARMNonresidue

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

theorem ModeledCPUABI.register_frame {s t : Arm64.State} (h : ModeledCPUABI s t) :
    RegisterFrame keepPlatform s t := by
  refine ⟨?_, h.vectors, h.fpsr, h.threadPointer⟩
  intro r held
  have bound : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true held
  let i : Fin 13 := ⟨r.toNat - 18, by omega⟩
  have eq : BitVec.ofNat 5 (18 + i.val) = r := by
    apply BitVec.eq_of_toNat_eq
    rw [show 18+i.val = r.toNat by change 18+(r.toNat-18) = r.toNat; omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.isLt]
  have saved := congrFun h.nonvolatile i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18+i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (18+i.val))) at saved
  simpa only [eq] using saved

structure NonresidueAccess (s : Arm64.State) : Prop where
  boundary : BlsFp2MulNr.ARM64.Boundary s
  copy : BlsFp2MulNr.ARM64.CopyAccess s
  returning : BlsFp2MulNr.ARM64.ReturnAccess s
  aligned : s.spAligned = true
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true

inductive ChildTrace (base : Word) (s t : Arm64.State) : Operation → List InstructionObservation → Prop where
  | multiply {a b events} : Replay (Image.multiply.program base) s BlsFp2Mul.ARM64.code events t →
      ChildTrace base s t (.multiply a b) events
  | add {a b events} : Replay (Image.addition.program base) s BlsFp2Add.ARM64.code events t →
      ChildTrace base s t (.add a b) events
  | subtract {a b events} : Replay (Image.subtract.program base) s BlsFp2Sub.ARM64.code events t →
      ChildTrace base s t (.subtract a b) events
  | nonresidue {a} {trace : BlsFp2MulNr.ARM64.Trace} : NonresidueAccess s →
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

theorem ChildResult.pointers {base : Word} {initial s t : Arm64.State} {site : Site} {events}
    (h : ChildResult base initial s t site events) (p : Pointers initial s) :
    Pointers initial t :=
  ⟨(h.registers.regs 19#5 (by decide)).trans p.result,
    (h.registers.regs 20#5 (by decide)).trans p.left,
    (h.registers.regs 21#5 (by decide)).trans p.right, h.stack.trans p.work⟩

structure ReducedInputs (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : reduced (read l m (Operation.firstArg op))
  second : ∀ b, Operation.secondArg op = some b → reduced (read l m b)

theorem child_execution {base : Word} (c : Invocation base) {s : Arm64.State} (site : Site)
    (placed : Loaded base s) (ctx : Context base c.cpu s) (go : Located base c.cpu s site)
    (inputs : ReducedInputs (layout c.cpu) s.mem site.operation) :
    ∃ out events, ChildResult base c.cpu s out site events := by
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b =>
    obtain ⟨events, path, step, ret, live, abi, trace⟩ :=
      multiply_execution c i a b placed ctx go inputs.first (inputs.second b rfl)
    exact ⟨_, events, path, .multiply trace, step, ret, live, abi.stack, ModeledCPUABI.register_frame abi⟩
  | add a b =>
    obtain ⟨events, path, step, ret, live, sp, registers, trace⟩ :=
      addition_execution c i a b placed ctx go inputs.first (inputs.second b rfl)
    exact ⟨_, events, path, .add trace, step, ret, live, sp, registers⟩
  | subtract a b =>
    obtain ⟨events, path, step, ret, live, sp, registers, trace⟩ :=
      subtraction_execution c i a b placed ctx go inputs.first (inputs.second b rfl)
    exact ⟨_, events, path, .subtract trace, step, ret, live, sp, registers⟩
  | nonresidue a =>
    obtain ⟨trace, route, path, step, ret, live, sp, registers⟩ :=
      nonresidue_execution c i a placed ctx go inputs.first
    obtain ⟨boundary, copy, returning, aligned, write⟩ := nonresidue_access c i a ctx go inputs.first
    exact ⟨_, trace.events s, path, .nonresidue ⟨boundary, copy, returning, aligned, write⟩ route,
      step, ret, live, sp, registers⟩

end Crypto.BlsFp6Mul.ARM64
