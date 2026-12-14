import Proofs.AES128CTR.ARM64BitsliceEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.AES128CTR.ARM64RegionsConformance
import Proofs.AES128CTR.ARM64PlatformFrame
import Proofs.AES128CTR.ARM64Timing
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_inside regionSlice_valid stackRegion
  stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Reference (AES128Key aes128Expand)
open EthLib.Cryptography.Aes (roundKey)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def expandScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (expandCallKeyRegion s).Contains p ∨
    (∃ r : CtrRoutine, (⟨(r.program base).base, (r.program base).code.length⟩ : Region).Contains p) ∨
    (⟨literalAddress base, literals.size⟩ : Region).Contains p
  exclusive p := (expandCallStackRegion s).Contains p ∨ (expandDestinationRegion s).Contains p

structure ExpandInvocation (base : BitVec 64) where
  cpu : Arm64.State
  key : AES128Key
  regions : ExpandCallRegions cpu
  keyApart : (expandCallKeyRegion cpu).Disjoint (expandDestinationRegion cpu)
  keyAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  outputAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  pc : cpu.pc = CtrRoutine.expand.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  returnOutside : ¬(bitsliceCodeRegion base .expand).Contains (cpu.readReg64 .lr)
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  fpcr : BitVec 32
  ownership : ∀ p, (expandScope base cpu).exclusive p → ¬(expandScope base cpu).shared p
  encoded : ∀ i : Fin 16, cpu.mem.read8 (atByte (cpu.readReg64 .x0) i.val) = key[i].toBitVec

structure ExpandResult {base : BitVec 64} (call : ExpandInvocation base) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = 0#64
  abi : NativeReturn call.cpu out
  platform : RegisterFrame nativeSaved call.cpu out
  schedule : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (subWordPlanes out (expandCallSlot call.cpu r)) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)
  frame : ∀ p, (expandScope base call.cpu).protected p → ¬(expandCallStackRegion call.cpu).Contains p →
    ¬(expandDestinationRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem expand_invocation_access {base : BitVec 64} (call : ExpandInvocation base) : ExpandCallAccess call.cpu :=
  expand_call_access_of_regions base call.cpu call.regions call.key call.encoded call.pc call.live call.code call.literals

private theorem expand_slot_base (s : Arm64.State) (r : Fin 11) :
    expandCallSlot s r = (regionSlice (expandDestinationRegion s) (64 * r.val) 64).base := by
  unfold expandCallSlot regionSlice expandDestinationRegion
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change _ + BitVec.ofNat 64 r.val * BitVec.ofNat 64 64 = _
  rw [← BitVec.ofNat_mul, Nat.mul_comm r.val]

private theorem expand_frame {base : BitVec 64} (call : ExpandInvocation base) (p : BitVec 64)
    (offStack : ¬(expandCallStackRegion call.cpu).Contains p)
    (offOutput : ¬(expandDestinationRegion call.cpu).Contains p) :
    (executeExpandCall call.cpu).mem.cells p = call.cpu.mem.cells p := by
  let s := call.cpu
  have access := expand_invocation_access call
  have valid : (expandCallStackRegion s).Valid := stackRegion_valid _ _ call.regions.available
  have saved : regionSlice (expandCallStackRegion s) 528 96 = stackRegion s.sp 96 :=
    stackRegion_slice _ 624 528 96 (by decide)
  have work : expandWorkRegion (expandCallEntry s) = regionSlice (expandCallStackRegion s) 0 528 := by
    obtain ⟨_, sp, _, _, _⟩ := expand_call_entry_effect s access
    have entrySP : (expandCallEntry s).sp = s.sp - 336#64 := by
      rw [sp, show savedFrame s = s.sp - 96#64 from rfl, BitVec.sub_sub]
      rfl
    unfold expandWorkRegion sboxStack expandCallStackRegion
    rw [entrySP, BitVec.sub_sub, stackRegion_slice _ 624 0 528 (by decide)]
    rfl
  have saveOff := caller_outside_delta _ (regionSlice_valid _ _ _ valid (by change 528 + 96 ≤ 624; decide)) p
    (fun h => offStack (regionSlice_inside _ _ _ valid (by change 528 + 96 ≤ 624; decide) p h))
  rw [saved] at saveOff
  have workOff := outside_raw_expansion_of_workspace (expandCallEntry s) p
    (by rw [work]; exact regionSlice_valid _ _ _ valid (by change 0 + 528 ≤ 624; decide))
    (by rw [work]; exact fun h => offStack (regionSlice_inside _ _ _ valid (by change 0 + 528 ≤ 624; decide) p h))
  have outputOff (r : Fin 11) : 64 ≤ (p - expandCallSlot s r).toNat := by
    rw [expand_slot_base]
    have fits : 64 * r.val + 64 ≤ (expandDestinationRegion s).bytes := by
      change 64 * r.val + 64 ≤ 704
      have := r.isLt
      omega
    exact caller_outside_delta _ (regionSlice_valid _ _ _ call.regions.outputValid fits) p
      (fun h => offOutput (regionSlice_inside _ _ _ call.regions.outputValid fits p h))
  exact (expand_call_ref s call.key access call.encoded).2.2.2.2.2 p saveOff workOff outputOff

def ExpandInvocation.Environment {base : BitVec 64} (call : ExpandInvocation base) :=
  BorrowEnvironment (expandScope base call.cpu) (fun _ => True)

set_option maxHeartbeats 2200000 in
private theorem expand_owned {base : BitVec 64} (c : ExpandInvocation base) :
    ∀ e ∈ expandEvents c.cpu, CallAccess (expandScope base c.cpu) (observedAccessEvent e) := by
  let scope := expandScope base c.cpu
  let v := view scope c.cpu
  have code : CtrCodeLoaded base v.mem := by
    intro routine
    apply code_view (c.code routine)
    intro i hi
    let region : Region := ⟨(routine.program base).base, (routine.program base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp (c.code routine)).2.1
    exact .inl (.inr (.inl ⟨routine, caller_region_contains_offset region valid i hi⟩))
  have literals : CtrLiteralsLoaded base v.mem := by
    apply code_view c.literals
    intro i hi
    let region : Region := ⟨(literalProgram base).base, (literalProgram base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp c.literals).2.1
    exact .inl (.inr (.inr (caller_region_contains_offset region valid i hi)))
  let clipped : ExpandInvocation base :=
    { c with
      cpu := v
      code := code
      literals := literals
      encoded := fun i => (Crypto.BlsFp6Mul.RISCV64.restricted_read8 scope _ _).trans (c.encoded i)
      regions := { c.regions with
        stackRead := fun p h => restrict_byte_read (.inr (.inl h)) (c.regions.stackRead p h)
        stackWrite := fun p h => restrict_byte_write (.inl h) (c.regions.stackWrite p h)
        keyRead := fun p h => restrict_byte_read (.inl (.inl h)) (c.regions.keyRead p h)
        outputRead := fun p h => restrict_byte_read (.inr (.inr h)) (c.regions.outputRead p h)
        outputWrite := fun p h => restrict_byte_write (.inr h) (c.regions.outputWrite p h) } }
  have replay := expand_call_native_observed base v c.key (expand_invocation_access clipped)
    clipped.encoded c.pc c.live code
  have rights := replay.borrowed_accesses (view_scoped scope c.cpu.mem)
  have same := expand_call_public_trace (s := v) (t := c.cpu) c.key c.key ⟨rfl, rfl, fun _ _ => rfl⟩ c.pc
    (expand_invocation_access clipped) (expand_invocation_access c) clipped.encoded c.encoded
    c.live c.live code c.code
  rwa [same] at rights

private theorem expand_saved_frame (s out : Arm64.State)
    (platform : RegisterFrame platformReserved s out)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    RegisterFrame nativeSaved s out := by
  refine ⟨?_, platform.vectors, platform.fpsr, platform.threadPointer⟩
  intro r kept
  have bound : 18 ≤ r ∧ r ≤ 30 := of_decide_eq_true kept
  have lo : 18 ≤ r.toNat := bound.1
  have hi : r.toNat ≤ 30 := bound.2
  have cases : r.toNat = 18 ∨ r.toNat = 19 ∨ r.toNat = 20 ∨ r.toNat = 21 ∨ r.toNat = 22 ∨ r.toNat = 23 ∨ r.toNat = 24 ∨ r.toNat = 25 ∨ r.toNat = 26 ∨ r.toNat = 27 ∨ r.toNat = 28 ∨ r.toNat = 29 ∨ r.toNat = 30 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : r = 18#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact platform.regs 18 (by decide)
  · have eq : r = 19#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨2, by decide⟩
  · have eq : r = 20#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨3, by decide⟩
  · have eq : r = 21#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨4, by decide⟩
  · have eq : r = 22#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨5, by decide⟩
  · have eq : r = 23#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨6, by decide⟩
  · have eq : r = 24#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨7, by decide⟩
  · have eq : r = 25#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨8, by decide⟩
  · have eq : r = 26#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨9, by decide⟩
  · have eq : r = 27#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨10, by decide⟩
  · have eq : r = 28#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨11, by decide⟩
  · have eq : r = 29#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨0, by decide⟩
  · have eq : r = 30#5 := BitVec.eq_of_toNat_eq h
    subst r
    exact saved ⟨1, by decide⟩


attribute [local irreducible] executeExpandCall expandEvents

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem expand_scheduled {base : BitVec 64} (call : ExpandInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (expandEvents call.cpu) out ∧
      (expandEvents call.cpu).length ≤ expandBudget ∧ ExpandResult call out ∧
      ∀ e ∈ expandEvents call.cpu, CallAccess (expandScope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have access := expand_invocation_access call
  have native := expand_call_native_observed base s call.key access call.encoded call.pc call.live call.code
  have effect := expand_call_ref_with_status s call.key access call.encoded
  have frame := expand_frame call
  generalize executeExpandCall s = serial at native effect frame
  obtain ⟨status, schedule, pc, sp, running, saved, _⟩ := effect
  have rights := expand_owned call
  obtain ⟨out, run, projection, cells⟩ := native.scheduled_owned env rights 0 s rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun state : Arm64.State => state.readReg64 r) projection).symm
  have abi : NativeReturn s out :=
    ⟨(congrArg Arm64.State.pc projection).symm.trans pc, (congrArg Arm64.State.sp projection).symm.trans sp,
      (congrArg Arm64.State.status projection).symm.trans (running.trans call.live),
      fun i => (reg _).trans (saved i)⟩
  refine ⟨out, run, expand_event_bound s, ⟨(reg _).trans status, abi,
    (expand_saved_frame s serial native.keeps_platform saved).of_projection projection, ?_, ?_⟩, rights⟩
  · intro r b
    have planes : subWordPlanes out (expandCallSlot s r) = subWordPlanes serial (expandCallSlot s r) := by
      funext i
      apply read64_eq_of_cells
      intro j
      have here := caller_region_contains_offset _ call.regions.outputValid (64 * r.val + 8 * i.val + j.val) (by
        change _ < 704
        have := r.isLt
        have := i.isLt
        have := j.isLt
        omega)
      apply (cells _ (.inr (.inr ?_))).symm
      simpa only [expand_slot_base, regionSlice, expandDestinationRegion, BitVec.ofNat_add, BitVec.add_assoc] using here
    rw [planes]
    exact schedule r b
  · intro p owned stack output
    exact (cells p owned).symm.trans (frame p stack output)

noncomputable def expandSpecification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := ExpandInvocation
  Environment := ExpandInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => expandScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := fun tick state => env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := ExpandResult c out.cpu ∧ out.fpcr = c.fpcr
  stepBound _ := expandBudget
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out.cpu ∧
    BitsliceFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out.cpu cost ∧
    BitsliceFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

namespace aes128_expand

noncomputable def requirements : Stateless.Requirements := expandSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine expandSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := expand_scheduled call env
    exact ⟨⟨out, call.fpcr⟩, _, ⟨ran, ran.bitslice_framed call.fpcr⟩, bound, ⟨result, rfl⟩, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := expand_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := expand_scheduled b envB
    have sameTrace := expand_call_public_trace a.key b.key same a.pc
      (expand_invocation_access a) (expand_invocation_access b)
      a.encoded b.encoded a.live b.live a.code b.code
    rw [← sameTrace] at traceB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, expandEvents a.cpu, profile.traceCost (expandEvents a.cpu),
      ⟨traceA.costed profile, traceA.bitslice_framed a.fpcr⟩, ⟨traceB.costed profile, traceB.bitslice_framed b.fpcr⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

end aes128_expand

theorem expand_preserves_fpcr {base} (call : ExpandInvocation base) (env : call.Environment)
    (events out) (run : expandSpecification.scheduled call env events out) : out.fpcr = call.fpcr :=
  run.2.preservesFPCR
end Crypto.AES128CTR.ARM64
