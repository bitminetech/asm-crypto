import Proofs.AES128CTR.ARM64EncryptRegions
import Proofs.AES128CTR.ARM64SboxABI
import Proofs.AES128CTR.ARM64Timing
import Proofs.AES128CTR.SboxReference
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView
import Models.ARM64CallFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
abbrev SboxFramedState := Crypto.ARM64.CallFrame.State

def sboxScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := ∃ r : CtrRoutine, (⟨(r.program base).base, (r.program base).code.length⟩ : Region).Contains p
  exclusive p := (sboxStackRegion s).Contains p ∨ (sboxDataRegion s).Contains p

structure SboxInvocation (base : BitVec 64) where
  cpu : Arm64.State
  regions : SboxRegions cpu
  dataAligned : (sboxBuffer cpu).toNat % 8 = 0
  pc : cpu.pc = CtrRoutine.sbox.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  fpcr : BitVec 32

def SboxInvocation.Environment {base : BitVec 64} (call : SboxInvocation base) :=
  BorrowEnvironment (sboxScope base call.cpu) (fun _ => True)

private theorem sbox_owned {base : BitVec 64} (c : SboxInvocation base) :
    ∀ e ∈ sboxEvents c.cpu, CallAccess (sboxScope base c.cpu) (observedAccessEvent e) := by
  let scope := sboxScope base c.cpu
  let v := view scope c.cpu
  have regions : SboxRegions v :=
    ⟨c.regions.available, c.regions.aligned, c.regions.dataValid, c.regions.apart,
      fun p h => restrict_byte_read (.inr (.inl h)) (c.regions.stackRead p h),
      fun p h => restrict_byte_write (.inl h) (c.regions.stackWrite p h),
      fun p h => restrict_byte_read (.inr (.inr h)) (c.regions.dataRead p h),
      fun p h => restrict_byte_write (.inr h) (c.regions.dataWrite p h)⟩
  have loaded : CtrCodeLoaded base v.mem := by
    intro r
    apply code_view (c.code r)
    intro i hi
    let region : Region := ⟨(r.program base).base, (r.program base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp (c.code r)).2.1
    exact .inl ⟨r, caller_region_contains_offset region valid i hi⟩
  have serial := sbox_native_observed base v (sbox_access_of_regions v regions) c.pc c.live loaded
  have footprint := serial.borrowed_accesses (view_scoped scope c.cpu.mem)
  have publicRegs : PublicRegisters [0#5, 30#5] v c.cpu := ⟨rfl, rfl, fun _ _ => rfl⟩
  have same := sbox_public_trace base v c.cpu (sbox_access_of_regions v regions)
    (sbox_access_of_regions _ c.regions) publicRegs c.pc c.live c.live loaded c.code
  rw [same] at footprint
  exact footprint

inductive SboxFramedSchedule (base : BitVec 64) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → SboxFramedState → List InstructionObservation → SboxFramedState → Prop where
  | nil (tick : Nat) (s : SboxFramedState) : SboxFramedSchedule base env tick s [] s
  | step {tick : Nat} {s out : SboxFramedState} {op} {routine : CtrRoutine} {rest}
      (allowed : Crypto.Poly1305.ARM64.LinkedOperation op)
      (running : (env.advance tick s.cpu).status = .Running)
      (site : (routine.program base).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (routine.program base).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : SboxFramedSchedule base env (tick + 1)
        ⟨Crypto.ChaCha20.ARM64.execute op (env.advance tick s.cpu), s.fpcr⟩ rest out) :
      SboxFramedSchedule base env tick s (instructionObservation op (env.advance tick s.cpu) :: rest) out

theorem CtrSchedule.sbox_framed {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (run : CtrSchedule base env tick s obs out) (fpcr : BitVec 32) :
    SboxFramedSchedule base env tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed live site fetched _ safe _ ih => exact .step allowed live site fetched safe ih

theorem SboxFramedSchedule.preservesFPCR {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (run : SboxFramedSchedule base env tick s obs out) : out.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

structure SboxCallResult {base : BitVec 64} (call : SboxInvocation base) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = call.cpu.readReg64 .lr
  stack : out.sp = call.cpu.sp
  live : out.status = .Running
  registers : RegisterFrame nativeSaved call.cpu out
  output : sboxLanes (readPlanes out.mem (sboxBuffer call.cpu)) =
    Crypto.Reference.aes128Sbox (sboxLanes (readPlanes call.cpu.mem (sboxBuffer call.cpu)))
  frame : ∀ p, (sboxScope base call.cpu).protected p → ¬(sboxStackRegion call.cpu).Contains p →
    ¬(sboxDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem sbox_frame {s : Arm64.State} (regions : SboxRegions s) (p : BitVec 64)
    (outsideStack : ¬(sboxStackRegion s).Contains p) (outsideData : ¬(sboxDataRegion s).Contains p) :
    (executeSbox s).mem.cells p = s.mem.cells p := by
  have stack : 288 ≤ (p - sboxStack s).toNat :=
    caller_outside_delta _ (stackRegion_valid _ _ regions.available) p outsideStack
  have data := caller_outside_delta _ regions.dataValid p outsideData
  apply (sbox_execution_effect s (sbox_access_of_regions s regions)).2.2.2.2.2.1 p _ _ data
  · intro slot
    exact region_store_delta _ _ _ 288 _ (by have := slot.isLt; omega) stack
  · exact region_store_delta _ _ 256 288 32 (by decide) stack

attribute [local irreducible] executeSbox sboxEvents

theorem sbox_scheduled {base : BitVec 64} (call : SboxInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (sboxEvents call.cpu) out ∧ SboxCallResult call out ∧
      ∀ e ∈ sboxEvents call.cpu, CallAccess (sboxScope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  let serial := executeSbox s
  have access := sbox_access_of_regions s call.regions
  have run := sbox_native_observed base s access call.pc call.live call.code
  have owned := sbox_owned call
  obtain ⟨out, path, cpu, memory⟩ := run.scheduled_owned env owned 0 s rfl (fun _ _ => rfl)
  obtain ⟨value, stack, live, ret, _⟩ := sbox_execution_effect s access
  have registers := sbox_register_frame s access
  have read (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  refine ⟨out, path, ⟨(read _).trans (sbox_status_zero s), (congrArg Arm64.State.pc cpu).symm.trans ret,
    (congrArg Arm64.State.sp cpu).symm.trans stack,
    (congrArg Arm64.State.status cpu).symm.trans (live.trans call.live),
    ⟨fun r kept => (read _).trans (registers.regs r kept),
      (congrArg Arm64.State.vregs cpu).symm.trans registers.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans registers.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans registers.threadPointer⟩, ?_, ?_⟩, owned⟩
  · have same : readPlanes out.mem (sboxBuffer s) = readPlanes serial.mem (sboxBuffer s) := by
      funext i
      apply read64_eq_of_cells
      intro j
      have inside := caller_region_contains_offset _ call.regions.dataValid (8 * i.val + j.val)
        (by change _ < 64; have := i.isLt; have := j.isLt; omega)
      exact (memory _ (.inr (.inr (by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using inside)))).symm
    rw [same, value, sbox_lanes_substitute]
  · intro p owned stack data
    exact (memory p owned).symm.trans (sbox_frame call.regions p stack data)

noncomputable def sboxSpecification : BorrowedNative where
  State := SboxFramedState
  Event := InstructionObservation
  Call := SboxInvocation
  Environment := SboxInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => sboxScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result call out := SboxCallResult call out.cpu ∧ out.fpcr = call.fpcr
  stepBound _ := 1175
  scheduled := fun {base} call env events out =>
    CtrSchedule base env 0 call.cpu events out.cpu ∧ SboxFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  costed := fun {base} call env profile events out cost =>
    CtrCostedRun base profile env 0 call.cpu events out.cpu cost ∧ SboxFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  samePublic a b := PublicRegisters [0#5, 30#5] a.cpu b.cpu

namespace aes128_sbox

noncomputable def requirements : Stateless.Requirements := sboxSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine sboxSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, result, rights⟩ := sbox_scheduled call env
    exact ⟨⟨out, call.fpcr⟩, _, ⟨ran, ran.sbox_framed call.fpcr⟩, (by change (sboxEvents call.cpu).length ≤ 1175; rw [sbox_event_count call.cpu]; decide +kernel), ⟨result, rfl⟩, fun e hit event selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _⟩ := sbox_scheduled a envA
    obtain ⟨outB, runB, _, _⟩ := sbox_scheduled b envB
    have equalTrace := sbox_public_trace base a.cpu b.cpu (sbox_access_of_regions _ a.regions)
      (sbox_access_of_regions _ b.regions) same a.pc a.live b.live a.code b.code
    rw [← equalTrace] at runB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, _, _,
      ⟨runA.costed profile, runA.sbox_framed a.fpcr⟩, ⟨runB.costed profile, runB.sbox_framed b.fpcr⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

end aes128_sbox
end Crypto.AES128CTR.ARM64
