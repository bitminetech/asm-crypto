import Proofs.X25519Invert.ARM64Registers
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped code_view restrict_byte_read restrict_byte_write)

def callerRegion (base : BitVec 64) : Region := ⟨base, 184⟩
def calleeRegion (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 multiplyOffset, 592⟩
def exponentRegion (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 exponentOffset, 32⟩

def codeRegion (base p : BitVec 64) : Prop :=
  (callerRegion base).Contains p ∨ (calleeRegion base).Contains p ∨ (exponentRegion base).Contains p

def invertScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := codeRegion base p ∨ ((inputRegionOf s).Contains p ∧ ¬(outputRegionOf s).Contains p)
  exclusive p := (outputRegionOf s).Contains p ∨ (stackRegionOf s).Contains p

structure Invocation (base : BitVec 64) where
  cpu : Arm64.State
  fpcr : BitVec 32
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
  disjoint : (inputRegionOf cpu).Disjoint (outputRegionOf cpu)
  alignedInput : (cpu.readReg64 .x0).toNat % 8 = 0
  alignedOutput : (cpu.readReg64 .x1).toNat % 8 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0


set_option maxRecDepth 32768 in
noncomputable def Invocation.clipped {base : BitVec 64} (c : Invocation base) : Invocation base := by
  let sc := invertScope base c.cpu
  refine { c with cpu := view sc c.cpu, caller := ?_, callee := ?_, exponentTable := ?_, regions := ?_ }
  · rw [view_mem]
    apply code_view c.caller
    intro i hi
    apply Or.inl; apply Or.inl; apply Or.inl
    have size : (image base).code.length = 184 := by change (image 0).code.length = 184; decide +kernel
    exact caller_region_contains_offset _ c.callerExtent _ (by simpa only [size] using hi)
  · rw [view_mem]
    apply code_view c.callee
    intro i hi
    apply Or.inl; apply Or.inl; apply Or.inr; apply Or.inl
    have size : (Routine.multiply.image base).code.length = 592 := by
      change (mulImage 0).code.length = 592
      decide +kernel
    exact caller_region_contains_offset _ c.calleeExtent _ (by simpa only [size] using hi)
  · rw [view_mem]
    apply code_view c.exponentTable
    intro i hi
    apply Or.inl; apply Or.inl; apply Or.inr; apply Or.inr
    have size : (exponentImage base).code.length = 32 := by
      change (exponentImage 0).code.length = 32
      decide +kernel
    exact caller_region_contains_offset _ c.exponentExtent _ (by simpa only [size] using hi)
  · refine { c.regions with stackRead := ?_, stackWrite := ?_, sourceRead := ?_, targetWrite := ?_ }
    · intro p h
      exact restrict_byte_read (.inr (.inr h)) (c.regions.stackRead p h)
    · intro p h
      exact restrict_byte_write (.inr h) (c.regions.stackWrite p h)
    · intro p h
      exact restrict_byte_read (.inl (.inr ⟨h, fun bad => c.disjoint p ⟨h, bad⟩⟩))
        (c.regions.sourceRead p h)
    · intro p h
      exact restrict_byte_write (.inl h) (c.regions.targetWrite p h)

theorem Invocation.clippedRights {base : BitVec 64} (c : Invocation base) :
    ScopedPermissions (invertScope base c.cpu) c.clipped.cpu.mem :=
  view_scoped _ _


def Invocation.Environment {base : BitVec 64} (c : Invocation base) :=
  BorrowEnvironment (invertScope base c.cpu) (fun _ => True)

structure Result {base : BitVec 64} (c : Invocation base) (out : Arm64.State) : Prop where
  exactValue : EthLib.Base.ByteOrder.ofLE (outputWords c.cpu out).bytes = representative (inputWords c.cpu).bytes
  success : out.readReg64 .x0 = 0
  fieldValue : Crypto.X25519.Mul.Standard.fieldValue (outputWords c.cpu out).bytes =
    reference (inputWords c.cpu).bytes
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

private theorem field_value_of_exact (a out : Crypto.X25519.Add.FieldElement)
    (exactValue : EthLib.Base.ByteOrder.ofLE out = representative a) :
    Crypto.X25519.Mul.Standard.fieldValue out = reference a := by
  apply (representsInverse_iff_fieldValue _ _).mp
  change EthLib.Base.ByteOrder.ofLE out % Crypto.X25519.Add.modulus = _
  rw [exactValue, representative_mod]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 32768 in
theorem scheduled_from_native {base : BitVec 64} (c : Invocation base) (env : c.Environment)
    {serial : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base c.cpu events serial) (value : NativeResult c.cpu serial)
    (boundaryState : serial = boundary c.cpu)
    (owned : ∀ e ∈ events, CallAccess (invertScope base c.cpu) (observedAccessEvent e)) :
    ∃ out, LinkedSchedule base env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (invertScope base c.cpu) (observedAccessEvent e) := by
  have pres : serial.readReg64 (.gpr 18) = c.cpu.readReg64 (.gpr 18) := by
    rw [boundaryState]
    exact boundary_platform c.cpu
  have abi := value.abi path pres
  obtain ⟨out, schedule, cpu, cells⟩ := path.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have output : outputWords c.cpu out = outputWords c.cpu serial := by
    apply readWords_of_cells
    intro n hn
    have inside : (outputRegionOf c.cpu).Contains (c.cpu.readReg64 .x1 + BitVec.ofNat 64 n) :=
      caller_region_contains_offset _ c.regions.targetValid n hn
    exact (cells _ (.inr (.inl inside))).symm
  refine ⟨out, schedule, ⟨?_, ?_, ?_, ?_, ?_, abi_trans abi (saved_abi_agrees cpu), ?_⟩, owned⟩
  · rw [output]
    exact value.value
  · simpa only [projection_read64] using
      (congrArg (fun s : Arm64.State => s.readReg64 .x0) cpu).symm.trans value.success
  · rw [output]
    exact field_value_of_exact _ _ value.value
  · exact (congrArg Arm64.State.pc cpu).symm.trans value.pc
  · exact (congrArg Arm64.State.status cpu).symm.trans value.live
  · intro p held noResult noStack
    exact (cells p held).symm.trans (value.outside p noStack noResult)

end Crypto.X25519.Invert.ARM64
