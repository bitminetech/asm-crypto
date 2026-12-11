import Proofs.X25519.ARM64LinkedBoundary
import Proofs.X25519.ARM64Platform

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells)

def codeRegion (program : Arm64.Program) : Region := ⟨program.base, program.code.length⟩

def codeAddress (base p : BitVec 64) : Prop :=
  (∃ program, ImageAt base program ∧ (codeRegion program).Contains p) ∨
    (codeRegion (Invert.ARM64.exponentImage (invertBase base))).Contains p

def callScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := codeAddress base p ∨ (inputScalar s).Contains p ∨ (inputCoordinate s).Contains p
  exclusive p := (stackAllocation s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : BitVec 64) extends Caller base where
  fpcr : BitVec 32
  alignedBase : base.toNat % 4 = 0
  codeExtent : ∀ program, ImageAt base program → (codeRegion program).Valid
  exponentExtent : (codeRegion (Invert.ARM64.exponentImage (invertBase base))).Valid
  codeApart : ∀ p, codeAddress base p → ¬ (stackAllocation cpu).Contains p ∧ ¬ (outputRegion cpu).Contains p
  permissions : ScopedPermissions (callScope base cpu) cpu.mem

def Invocation.Environment {base : BitVec 64} (c : Invocation base) :=
  BorrowEnvironment (callScope base c.cpu) (fun _ => True)

def Invocation.publicBoundary {base : BitVec 64} (c : Invocation base) : PublicBoundary Unit :=
  ⟨c.cpu.readReg64 .x0, c.cpu.readReg64 .x1, c.cpu.readReg64 .x2, c.cpu.sp, base,
    c.cpu.readReg64 .lr, ()⟩

def Invocation.publiclyAgrees {base : BitVec 64} (a b : Invocation base) : Prop :=
  SamePublic a.publicBoundary b.publicBoundary a.toCaller.scalar a.toCaller.coordinate
    b.toCaller.scalar b.toCaller.coordinate

structure Result {base : BitVec 64} (c : Invocation base) (out : Arm64.State) : Prop where
  abi : ModeledCPUABI c.cpu out
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  value : (out.readReg64 .x0, (readWords out.mem (outputRegion c.cpu).base).bytes) =
    let answer := referenceResult c.toCaller.scalar c.toCaller.coordinate
      (readWords c.cpu.mem (outputRegion c.cpu).base).bytes
    (BitVec.ofNat 64 answer.1.code, answer.2)
  outside : ∀ p, (callScope base c.cpu).protected p → ¬ (outputRegion c.cpu).Contains p →
    ¬ (stackAllocation c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem native_abi {base : BitVec 64} {c : Caller base} {out : Arm64.State}
    {events : List InstructionObservation}
    (run : NativeResult c out) (path : LinkedReplay base c.cpu events out) : ModeledCPUABI c.cpu out := by
  obtain ⟨platform, vectors, fpsr, tls⟩ := path.platform_frame
  refine ⟨?_, run.stack, vectors, fpsr, tls⟩
  funext i
  obtain ⟨i, hi⟩ := i
  interval_cases i

  all_goals first
    | exact platform
    | exact run.registers (⟨2, by decide⟩ : Fin 12)
    | exact run.registers (⟨3, by decide⟩ : Fin 12)
    | exact run.registers (⟨4, by decide⟩ : Fin 12)
    | exact run.registers (⟨5, by decide⟩ : Fin 12)
    | exact run.registers (⟨6, by decide⟩ : Fin 12)
    | exact run.registers (⟨7, by decide⟩ : Fin 12)
    | exact run.registers (⟨8, by decide⟩ : Fin 12)
    | exact run.registers (⟨9, by decide⟩ : Fin 12)
    | exact run.registers (⟨10, by decide⟩ : Fin 12)
    | exact run.registers (⟨11, by decide⟩ : Fin 12)
    | exact run.registers (⟨0, by decide⟩ : Fin 12)
    | exact run.registers (⟨1, by decide⟩ : Fin 12)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem native_outside {base : BitVec 64} {c : Caller base} {out : Arm64.State}
    (run : NativeResult c out) (p : BitVec 64)
    (noDest : ¬ (outputRegion c.cpu).Contains p) (noStack : ¬ (stackAllocation c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨before, _, body, returned, _⟩ := run.path
  have restore := c.leave body
  have atStack := c.body_layout.1
  obtain ⟨fields, scratch, deep, temp⟩ := allocation_outside c.allocated p noStack
  have safe : 32 ≤ (p - c.body.readReg64 .x20).toNat := by
    rw [c.body_layout.2]
    exact caller_outside_delta _ c.outputExtent p noDest
  rw [returned, restore.memory]
  exact (body.cells p (by simpa only [atStack] using fields) (by rwa [atStack]) (by rwa [atStack])
    (by rwa [atStack]) safe).trans (c.entry_keeps_outside p noStack)

theorem scheduled_from_native {base : BitVec 64} (c : Invocation base) (env : c.Environment)
    {serial : Arm64.State} {events : List InstructionObservation}
    (run : NativeResult c.toCaller serial) (path : LinkedReplay base c.cpu events serial) :
    ∃ out, LinkedSchedule base env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, cpu, same⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have abi := native_abi run path
  have related : ModeledCPUABI c.cpu out := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext i
      exact (congrArg (fun st => nonvolatile st i) cpu).symm.trans (congrFun abi.nonvolatile i)
    · exact (congrArg Arm64.State.sp cpu).symm.trans abi.stack
    · exact (congrArg Arm64.State.vregs cpu).symm.trans abi.vectors
    · exact (congrArg Arm64.State.fpsr cpu).symm.trans abi.fpsr
    · exact (congrArg Arm64.State.tpidrEl0 cpu).symm.trans abi.threadPointer
  have output : readWords out.mem (outputRegion c.cpu).base = readWords serial.mem (outputRegion c.cpu).base := by
    apply readWords_of_cells
    intro j fits
    exact (same _ (.inr (.inr (caller_region_contains_offset _ c.outputExtent j fits)))).symm
  have status : out.readReg64 .x0 = serial.readReg64 .x0 :=
    (congrArg (fun st : Arm64.State => st.readReg64 .x0) cpu).symm
  refine ⟨out, schedule, ⟨related, (congrArg Arm64.State.pc cpu).symm.trans run.pc,
    (congrArg Arm64.State.status cpu).symm.trans run.live, ?_, ?_⟩, path.borrowed_accesses c.permissions⟩
  · rw [output, status]
    exact run.result
  · intro p held noDest noStack
    exact (same p held).symm.trans (native_outside run p noDest noStack)

end Crypto.X25519.Ladder.ARM64
