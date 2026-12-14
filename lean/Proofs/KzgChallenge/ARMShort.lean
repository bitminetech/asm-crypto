import Proofs.KzgChallenge.ARMSerial
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution replay_linked)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restore_linked_path restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Poly1305.ARM64 (Replay)
open Qualified (rejectOps shortTrace RejectionGrants)

def shortFrame (s : State) : Region := stackRegion s.sp 96

def allocation (s : State) : Region :=
  ⟨s.readReg64 .x2, (s.mem.read64 (s.readReg64 .x2)).toNat⟩

def shortShared (base : Word) (s : State) : List Region :=
  [blobRegion s, commitmentRegion s, resultRegion s, allocation s, capacityRegion s, ⟨base, 232⟩]

def shortScope (base : Word) (s : State) : BorrowScope where
  shared p := ∃ r ∈ shortShared base s, r.Contains p
  exclusive p := (shortFrame s).Contains p

structure Short (image : Image) (base : Word) where
  cpu : State
  pc : cpu.pc = base
  running : cpu.status = .Running
  stackAligned : cpu.sp.toNat % 16 = 0
  stackAvailable : 96 ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  header : 8 ≤ (allocation cpu).bytes
  short : (allocation cpu).bytes < 131240
  valid : ∀ r ∈ shortShared base cpu, r.Valid
  validStack : (shortFrame cpu).Valid
  disjoint : ∀ r ∈ shortShared base cpu, (shortFrame cpu).Disjoint r
  loaded : (text image base .wrapper).CodeLoaded cpu.mem
  readable : ∀ p, (shortScope base cpu).protected p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (shortFrame cpu).Contains p → cpu.mem.canWrite p 1 = true

variable {image : Image} {base : Word}

noncomputable def Short.small (c : Short image base) := view (shortScope base c.cpu) c.cpu

private theorem alignment_mask (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (p &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem Short.grants (c : Short image base) : RejectionGrants c.small := by
  have read (p : Word) (held : (shortScope base c.cpu).protected p) :
      c.small.mem.canRead p 1 = true := restrict_byte_read held (c.readable p held)
  have write (p : Word) (held : (shortFrame c.cpu).Contains p) :
      c.small.mem.canWrite p 1 = true :=
    restrict_byte_write (sc := shortScope base c.cpu) held (c.writable p held)
  have member : capacityRegion c.cpu ∈ shortShared base c.cpu := by simp [shortShared]
  have aligned := stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide) c.stackAvailable
  refine ⟨?_, alignment_mask _ aligned, ?_, ?_, ?_, ?_⟩
  · change c.cpu.spAligned = true
    simp [Arm64.State.spAligned, alignment_mask _ c.stackAligned]
  · intro i
    exact caller_region_read _ _ c.validStack (fun p hp => read p (.inr hp)) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    exact caller_region_write _ _ c.validStack write (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · have capacity := caller_region_read _ _ (c.valid _ member)
      (fun p hp => read p (.inl ⟨_, member, hp⟩)) 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using capacity
  · intro i
    exact caller_outside_delta _ c.validStack _ (fun bad =>
      c.disjoint _ member _ ⟨bad, caller_region_contains_offset _ (c.valid _ member) i.val i.isLt⟩)

private theorem wrapper_program (image : Image) (base : Word) :
    Qualified.program image.delivery base = text image base .wrapper := by
  have eq : (Qualified.program image.delivery 0#64).code = (text image 0#64 .wrapper).code := by
    cases image <;> decide +kernel
  change {Arm64.Program.ofSvc Arm64.noSyscalls with base := base, code := (Qualified.program image.delivery 0#64).code} = _
  rw [eq]
  rfl

theorem Short.code (c : Short image base) :
    (Qualified.program image.delivery base).CodeLoaded c.small.mem := by
  rw [wrapper_program]
  apply code_view (sc := shortScope base c.cpu) c.loaded
  intro i hi
  have size : (text image base .wrapper).code.length = 232 := by
    change (codeAt image.linked 0#64).code.length = _
    cases image <;> decide +kernel
  rw [size] at hi
  have mem : (⟨base, 232⟩ : Region) ∈ shortShared base c.cpu := by simp [shortShared]
  exact .inl ⟨_, mem, caller_region_contains_offset _ (c.valid _ mem) i hi⟩

private theorem replay_output {program : Arm64.Program} {s out ops obs}
    (path : Replay program s ops obs out) : runDecoded ops s = out := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

structure Short.Result (c : Short image base) (out : State) : Prop where
  status : out.readReg64 .x0 = 1#64
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  unchanged : ∀ r ∈ shortShared base c.cpu, ∀ p, r.Contains p → out.mem.cells p = c.cpu.mem.cells p

def Short.events (c : Short image base) :=
  shortTrace base c.cpu.sp (c.cpu.readReg64 .x2) (c.cpu.readReg64 .lr)

theorem Short.execute (c : Short image base) (env : BorrowEnvironment (shortScope base c.cpu) (fun _ => True)) :
    ∃ out, LinkedSchedule (text image base) env 0 c.cpu c.events out ∧
      c.events.length ≤ stepBound ∧ Short.Result c out ∧
      ∀ e ∈ c.events, CallAccess (shortScope base c.cpu) (observedAccessEvent e) := by
  have smallSize : (c.small.mem.read64 (c.small.readReg64 .x2)).toNat < 131240 := by
    change ((restrictMem _ c.cpu.mem).read64 (c.cpu.readReg64 .x2)).toNat < _
    rw [restricted_read64]
    exact c.short
  obtain ⟨events, last, replay, trace, size, returned, stack, live, status, saved, _⟩ :=
    Qualified.rejection_replay image base c.small c.grants c.pc c.running c.code smallSize
  change events = c.events at trace
  subst events
  rw [wrapper_program] at replay
  have path : LinkedExecution (text image base) c.small c.events last :=
    replay_linked (routine := Routine.wrapper) replay (by decide +kernel)
  have owned := path.borrowed_accesses (view_scoped (shortScope base c.cpu) c.cpu.mem)
  obtain ⟨serial, ran, exactView, frame⟩ :=
    restore_linked_path (scope := shortScope base c.cpu) path c.cpu rfl
  obtain ⟨out, scheduled, cpu, cells⟩ := ran.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have projection : CPUProjection last = CPUProjection out := by rw [exactView]; exact cpu
  have regs := decoded_register_frame keepPlatformRegister rejectOps c.small (by decide +kernel)
  rw [replay_output replay] at regs
  have reg (r : Arm64.Reg) : out.readReg64 r = last.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) projection).symm
  refine ⟨out, scheduled, by rw [size]; decide, ⟨(reg _).trans status,
    (congrArg State.pc projection).symm.trans returned, (congrArg State.status projection).symm.trans live,
    ⟨?_, (congrArg State.sp projection).symm.trans stack, (congrArg State.vregs projection).symm.trans regs.vectors,
      (congrArg State.fpsr projection).symm.trans regs.fpsr,
      (congrArg State.tpidrEl0 projection).symm.trans regs.threadPointer⟩, ?_⟩, owned⟩
  · funext i
    unfold nonvolatile
    refine (reg _).trans ?_
    by_cases x18 : i.val = 0
    · rw [x18]
      exact regs.regs 18#5 (by decide)
    · obtain ⟨j, eq⟩ := saved_index i x18
      rw [← eq]
      exact saved j
  · intro r member p held
    exact (cells p (.inl ⟨r, member, held⟩)).symm.trans
      (frame p fun hit => c.disjoint _ member _ ⟨hit, held⟩)

end Crypto.Kzg.Challenge.ARM64
