import Proofs.AES128CTR.ARM64MixRegions
import Proofs.AES128CTR.ARM64Timing
import Proofs.AES128CTR.MixReference
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.ARM64BitsliceEqual
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells savedRegister)
open Crypto.Reference (aes128Mix)

def mixSelectorRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 8⟩

def mixScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (mixKeyRegion s).Contains p ∨ (mixSelectorRegion s).Contains p ∨
    (∃ r : CtrRoutine, (⟨(r.program base).base, (r.program base).code.length⟩ : Region).Contains p) ∨
    (⟨(literalProgram base).base, (literalProgram base).code.length⟩ : Region).Contains p
  exclusive p := (mixScratchRegion s).Contains p ∨ (mixDataRegion s).Contains p

structure MixInvocation (base : BitVec 64) where
  cpu : Arm64.State
  regions : MixRegions cpu
  dataAligned : (mixBuffer cpu).toNat % 8 = 0
  keyAligned : (mixKeyBuffer cpu).toNat % 8 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  pc : cpu.pc = CtrRoutine.mix.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  selectorAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  selectorValid : (mixSelectorRegion cpu).Valid
  selectorRead : ∀ p, (mixSelectorRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  returnOutside : ¬(bitsliceCodeRegion base .mix).Contains (cpu.readReg64 .lr)
  fpcr : BitVec 32
  ownership : ∀ p, (mixScope base cpu).exclusive p → ¬(mixScope base cpu).shared p

def MixInvocation.Environment {base : BitVec 64} (call : MixInvocation base) :=
  BorrowEnvironment (mixScope base call.cpu) (fun _ => True)

def MixInvocation.reference {base : BitVec 64} (call : MixInvocation base) (block : Fin 4) :=
  aes128Mix (blockInPlanes (planeFrom call.cpu (mixBuffer call.cpu)) block)
    (blockInPlanes (planeFrom call.cpu (mixKeyBuffer call.cpu)) block) (mixSelector call.cpu != 0#64)

structure MixReturn (s out : Arm64.State) : Prop where
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

structure MixResult {base : BitVec 64} (call : MixInvocation base) (out : Arm64.State) : Prop where
  abi : MixReturn call.cpu out
  status : out.readReg64 .x0 = 0#64
  registers : RegisterFrame nativeSaved call.cpu out
  blocks : ∀ block, blockInPlanes (planeFrom out (mixBuffer call.cpu)) block = call.reference block
  frame : ∀ p, (mixScope base call.cpu).protected p → ¬(mixScratchRegion call.cpu).Contains p →
    ¬(mixDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem MixInvocation.access {base : BitVec 64} (c : MixInvocation base) : MixCallAccess c.cpu :=
  mix_call_access_of_regions base c.cpu c.regions c.literals c.pc (by
    simpa only [mixSelectorRegion, BitVec.add_zero] using
      caller_region_read c.cpu.mem (mixSelectorRegion c.cpu) c.selectorValid c.selectorRead 0 8 (by change 0 + 8 ≤ 8; decide))

private theorem mix_owned {base : BitVec 64} (c : MixInvocation base) :
    ∀ e ∈ mixCallEvents c.cpu, CallAccess (mixScope base c.cpu) (observedAccessEvent e) := by
  let scope := mixScope base c.cpu
  let v := view scope c.cpu
  have code : CtrCodeLoaded base v.mem := by
    intro routine
    apply code_view (c.code routine)
    intro i hi
    let region : Region := ⟨(routine.program base).base, (routine.program base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp (c.code routine)).2.1
    exact .inl (.inr (.inr (.inl ⟨routine, caller_region_contains_offset region valid i hi⟩)))
  have literalsLoaded : CtrLiteralsLoaded base v.mem := by
    apply code_view c.literals
    intro i hi
    let region : Region := ⟨(literalProgram base).base, (literalProgram base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp c.literals).2.1
    exact .inl (.inr (.inr (.inr (caller_region_contains_offset region valid i hi))))
  let clipped : MixInvocation base :=
    { c with
      cpu := v
      code := code
      literals := literalsLoaded
      selectorRead := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.selectorRead p h)
      regions := { c.regions with
        scratchRead := fun p h => restrict_byte_read (.inr (.inl h)) (c.regions.scratchRead p h)
        scratchWrite := fun p h => restrict_byte_write (.inl h) (c.regions.scratchWrite p h)
        dataRead := fun p h => restrict_byte_read (.inr (.inr h)) (c.regions.dataRead p h)
        dataWrite := fun p h => restrict_byte_write (.inr h) (c.regions.dataWrite p h)
        keyRead := fun p h => restrict_byte_read (.inl (.inl h)) (c.regions.keyRead p h) } }
  have replay := mix_call_observed base v clipped.access c.pc c.live code
  have footprint := replay.borrowed_accesses (view_scoped scope c.cpu.mem)
  have same := mix_call_public_trace (s := v) (t := c.cpu) ⟨rfl, rfl, fun _ _ => rfl⟩
    (restricted_read64 scope c.cpu.mem _) c.pc clipped.access c.access c.live c.live code c.code
  rw [same] at footprint
  exact footprint

private theorem mix_caller_registers (s : Arm64.State) :
    ∀ i : Fin 12, (executeMixCall s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  intro i
  fin_cases i <;> exact (mix_call_register_frame s).regs _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem mix_scheduled {base : BitVec 64} (call : MixInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (mixCallEvents call.cpu) out ∧
      (mixCallEvents call.cpu).length ≤ 359 ∧ MixResult call out ∧
      ∀ e ∈ mixCallEvents call.cpu, CallAccess (mixScope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have access := call.access
  have run := mix_call_observed base s access call.pc call.live call.code
  obtain ⟨planes, stack, running, ret, frame, _, _⟩ := mix_call_effect s access
  have owned := mix_owned call
  obtain ⟨out, scheduled, cpu, cells⟩ :=
    run.scheduled_owned env owned 0 s rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = (executeMixCall s).readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun state : Arm64.State => state.readReg64 r) cpu).symm
  have returned : MixReturn s out :=
    ⟨(congrArg Arm64.State.pc cpu).symm.trans ret, (congrArg Arm64.State.sp cpu).symm.trans stack,
      (congrArg Arm64.State.status cpu).symm.trans (running.trans call.live),
      fun i => (reg _).trans (mix_caller_registers s i)⟩
  refine ⟨out, scheduled, mix_call_event_bound s, ⟨returned, (reg _).trans (mix_call_status_zero s), ?_, ?_, ?_⟩, owned⟩
  · have serial := mix_call_register_frame s
    refine ⟨fun r keep => ?_, ?_, ?_, ?_⟩
    · have same := congrArg (fun state : Arm64.State => state.readReg64 (.gpr r)) cpu
      exact (by simpa only [projection_read64] using same.symm :
        out.readReg64 (.gpr r) = (executeMixCall s).readReg64 (.gpr r)).trans (serial.regs r keep)
    · exact (congrArg Arm64.State.vregs cpu).symm.trans serial.vectors
    · exact (congrArg Arm64.State.fpsr cpu).symm.trans serial.fpsr
    · exact (congrArg Arm64.State.tpidrEl0 cpu).symm.trans serial.threadPointer
  · have same : planeFrom out (mixBuffer s) = planeFrom (executeMixCall s) (mixBuffer s) := by
      funext i
      apply read64_eq_of_cells
      intro j
      have inside : (mixDataRegion s).Contains (planeAddress (mixBuffer s) i + BitVec.ofNat 64 j.val) := by
        unfold planeAddress
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ call.regions.dataValid _ (by
          have := i.isLt
          have := j.isLt
          change 8 * i.val + j.val < 64
          omega)
      exact (cells _ (.inr (.inr inside))).symm
    intro b
    rw [same, planes]
    exact mix_round_reference _ _ _ _
  · intro p owned stackAway dataAway
    exact (cells p owned).symm.trans (frame p (caller_outside_delta _ call.regions.dataValid p dataAway)
      (fun _ => caller_outside_delta _ (stackRegion_valid _ _ call.regions.available) p stackAway))

noncomputable def mixSpecification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := MixInvocation
  Environment := MixInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => mixScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := fun tick state => env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := MixResult c out.cpu ∧ out.fpcr = c.fpcr
  stepBound _ := 359
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out.cpu ∧
    BitsliceFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out.cpu cost ∧
    BitsliceFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  samePublic a b := PublicRegisters [0#5, 1#5, 2#5, 30#5] a.cpu b.cpu ∧ mixSelector a.cpu = mixSelector b.cpu

namespace aes128_mix

noncomputable def requirements : Stateless.Requirements := mixSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine mixSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := mix_scheduled call env
    exact ⟨⟨out, call.fpcr⟩, _, ⟨ran, ran.bitslice_framed call.fpcr⟩, bound, ⟨result, rfl⟩, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := mix_scheduled a envA
    obtain ⟨outB, runB, _, _, _⟩ := mix_scheduled b envB
    have equalTrace := mix_call_public_trace same.1 same.2 a.pc a.access b.access a.live b.live a.code b.code
    rw [← equalTrace] at runB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, mixCallEvents a.cpu, profile.traceCost (mixCallEvents a.cpu),
      ⟨runA.costed profile, runA.bitslice_framed a.fpcr⟩, ⟨runB.costed profile, runB.bitslice_framed b.fpcr⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

#print axioms equal

end aes128_mix
end Crypto.AES128CTR.ARM64

namespace Crypto.AES128CTR.ARM64

theorem mix_preserves_fpcr {base} {c : MixInvocation base} {env : c.Environment} {events out}
    (run : mixSpecification.scheduled c env events out) : out.fpcr = c.fpcr :=
  run.2.preservesFPCR

end Crypto.AES128CTR.ARM64
