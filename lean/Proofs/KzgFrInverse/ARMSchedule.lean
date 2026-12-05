import Proofs.KzgFrInverse.ARMRegisters

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure ScheduleResult {base : Word} (c : Invocation base) (out : State) : Prop where
  pc : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  status : out.status = .Running
  value : (readLimbs out.mem (c.cpu.readReg64 .x0)).value =
    encodeValue (Fr.inverse (decodeValue (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value))
  frame : ∀ p, (scope base c.cpu).protected p → ¬(totalStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem result_memory {base : Word} (c : Invocation base) {actual expected : State}
    (same : SameCellsOn (scope base c.cpu).protected expected.mem actual.mem) :
    readLimbs actual.mem (c.cpu.readReg64 .x0) = readLimbs expected.mem (c.cpu.readReg64 .x0) := by
  have word (i : Fin 4) :
      actual.mem.read64 (c.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
        expected.mem.read64 (c.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply Eq.symm
    apply same
    apply Or.inr
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.output _ (by
      change 8 * i.val + j.val < 32
      have := i.isLt; have := j.isLt
      omega)
  let p := c.cpu.readReg64 .x0
  have a : actual.mem.read64 (p + 0#64) = expected.mem.read64 (p + 0#64) := word 0
  have b : actual.mem.read64 (p + 8#64) = expected.mem.read64 (p + 8#64) := word 1
  have d : actual.mem.read64 (p + 16#64) = expected.mem.read64 (p + 16#64) := word 2
  have e : actual.mem.read64 (p + 24#64) = expected.mem.read64 (p + 24#64) := word 3
  rw [BitVec.add_zero] at a
  change readLimbs actual.mem p = readLimbs expected.mem p
  simp only [readLimbs, a, b, d, e]

private theorem transfer_abi {s expected actual : State} (beforeABI : ModeledCPUABI s expected)
    (cpu : CPUProjection expected = CPUProjection actual) : ModeledCPUABI s actual := by
  have regs := congrArg nonvolatile cpu
  have stack := congrArg State.sp cpu
  have vectors := congrArg State.vregs cpu
  have fpsr := congrArg State.fpsr cpu
  have thread := congrArg State.tpidrEl0 cpu
  exact ⟨regs.symm.trans beforeABI.nonvolatile, stack.symm.trans beforeABI.stack,
    vectors.symm.trans beforeABI.vectors, fpsr.symm.trans beforeABI.fpsr,
    thread.symm.trans beforeABI.threadPointer⟩

theorem scheduled_with_trace {base : Word} (c : Invocation base) {serialOut : State} {obs : List InstructionObservation}
    (actual : SerialResult c serialOut) (serialPath : LinkedExecution (imageAt base) c.cpu obs serialOut)
    (env : c.Environment) (tick : Nat) :
    ∃ out, LinkedSchedule (imageAt base) env tick c.cpu obs out ∧
      (∀ e ∈ obs, CallAccess (scope base c.cpu) (observedAccessEvent e)) ∧ ScheduleResult c out := by
  obtain ⟨out, schedule, cpu, cells⟩ := serialPath.scheduled env c.permissions tick c.cpu rfl (fun _ _ => rfl)
  have value := congrArg Crypto.P256.ModAdd.Words.value (result_memory c cells)
  exact ⟨out, schedule, serialPath.borrowed_accesses c.permissions,
    (congrArg State.pc cpu).symm.trans actual.returnPC, transfer_abi actual.abi cpu,
    (congrArg State.status cpu).symm.trans actual.status, value.trans actual.value,
    fun p held stack separate => (cells p held).symm.trans (actual.frame p stack separate)⟩

theorem scheduled_transfer {base : Word} (c : Invocation base) {serialOut : State}
    (actual : SerialResult c serialOut) (env : c.Environment) (tick : Nat) :
    ∃ obs out, LinkedSchedule (imageAt base) env tick c.cpu obs out ∧
      (∀ e ∈ obs, CallAccess (scope base c.cpu) (observedAccessEvent e)) ∧ ScheduleResult c out := by
  obtain ⟨obs, serialPath⟩ := actual.path
  obtain ⟨out, rest⟩ := scheduled_with_trace c actual serialPath env tick
  exact ⟨obs, out, rest⟩

attribute [local irreducible] serial

theorem scheduled_result {base : Word} (c : Invocation base) (env : c.Environment) (tick : Nat) :
    ∃ obs out, LinkedSchedule (imageAt base) env tick c.cpu obs out ∧
      (∀ e ∈ obs, CallAccess (scope base c.cpu) (observedAccessEvent e)) ∧ ScheduleResult c out :=
  scheduled_transfer c (serial_result c) env tick

end Crypto.Kzg.FrInverse.ARM64
