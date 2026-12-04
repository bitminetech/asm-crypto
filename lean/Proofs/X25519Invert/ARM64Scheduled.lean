import Proofs.X25519Invert.ARM64Registers

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.X25519.Add.ARM64 (readWords)

def callerRegion (base : BitVec 64) : Region := ⟨base, 176⟩
def calleeRegion (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 multiplyOffset, 588⟩
def exponentRegion (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 exponentOffset, 32⟩

def codeRegion (base p : BitVec 64) : Prop :=
  (callerRegion base).Contains p ∨ (calleeRegion base).Contains p ∨ (exponentRegion base).Contains p

def invertScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := codeRegion base p ∨ ((inputRegionOf s).Contains p ∧ ¬(outputRegionOf s).Contains p)
  exclusive p := (outputRegionOf s).Contains p ∨ (stackRegionOf s).Contains p

structure Invocation (base : BitVec 64) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  caller : (image base).CodeLoaded cpu.mem
  callee : (Routine.multiply.image base).CodeLoaded cpu.mem
  exponentTable : (exponentImage base).CodeLoaded cpu.mem
  callerExtent : (callerRegion base).Valid
  calleeExtent : (calleeRegion base).Valid
  exponentExtent : (exponentRegion base).Valid
  regions : EntryRegions cpu
  codeApart : ∀ p, codeRegion base p → ¬(outputRegionOf cpu).Contains p ∧ ¬(stackRegionOf cpu).Contains p
  alignedInput : (cpu.readReg64 .x1).toNat % 8 = 0
  alignedOutput : (cpu.readReg64 .x0).toNat % 8 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  permissions : ScopedPermissions (invertScope base cpu) cpu.mem

def Invocation.Environment {base : BitVec 64} (c : Invocation base) :=
  BorrowEnvironment (invertScope base c.cpu) (fun _ => True)

structure Result {base : BitVec 64} (c : Invocation base) (out : Arm64.State) : Prop where
  fieldValue : RepresentsInverse (inputWords c.cpu).bytes (outputWords c.cpu out).bytes
  pc : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (invertScope base c.cpu).protected p → ¬(outputRegionOf c.cpu).Contains p →
    ¬(stackRegionOf c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem saved_abi_agrees {s t : Arm64.State} (agree : CPUProjection s = CPUProjection t) :
    ModeledCPUABI s t := by
  refine ⟨?_, (congrArg Arm64.State.sp agree).symm, (congrArg Arm64.State.vregs agree).symm,
    (congrArg Arm64.State.fpsr agree).symm, (congrArg Arm64.State.tpidrEl0 agree).symm⟩
  funext i
  exact (congrArg (fun st : Arm64.State => nonvolatile st i) agree).symm

private theorem abi_trans {s t u : Arm64.State} (a : ModeledCPUABI s t) (b : ModeledCPUABI t u) : ModeledCPUABI s u :=
  ⟨b.nonvolatile.trans a.nonvolatile, b.stack.trans a.stack, b.vectors.trans a.vectors, b.fpsr.trans a.fpsr,
    b.threadPointer.trans a.threadPointer⟩

theorem scheduled_from_native {base : BitVec 64} (c : Invocation base) (env : c.Environment)
    {serial : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base c.cpu events serial) (value : NativeResult c.cpu serial)
    (boundaryState : serial = boundary c.cpu) :
    ∃ out, LinkedSchedule base env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (invertScope base c.cpu) (observedAccessEvent e) := by
  have pres : serial.readReg64 (.gpr 18) = c.cpu.readReg64 (.gpr 18) := by
    rw [boundaryState]
    exact boundary_platform c.cpu
  have abi := value.abi path pres
  obtain ⟨out, schedule, cpu, cells⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have output : outputWords c.cpu out = outputWords c.cpu serial := by
    apply readWords_of_cells
    intro n hn
    have inside : (outputRegionOf c.cpu).Contains (c.cpu.readReg64 .x0 + BitVec.ofNat 64 n) :=
      caller_region_contains_offset _ c.regions.targetValid n hn
    exact (cells _ (.inr (.inl inside))).symm
  refine ⟨out, schedule, ⟨?_, ?_, ?_, abi_trans abi (saved_abi_agrees cpu), ?_⟩,
    path.borrowed_accesses c.permissions⟩
  · rw [output]
    exact value.value
  · exact (congrArg Arm64.State.pc cpu).symm.trans value.pc
  · exact (congrArg Arm64.State.status cpu).symm.trans value.live
  · intro p held noResult noStack
    exact (cells p held).symm.trans (value.outside p noStack noResult)

end Crypto.X25519.Invert.ARM64
