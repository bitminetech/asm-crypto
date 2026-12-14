import Proofs.AES128CTR.ARM64BitsliceEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.AES128CTR.ARM64EncryptRegions
import Proofs.AES128CTR.ARM64PlatformFrame
import Proofs.AES128CTR.ARM64RegionsConformance
import Proofs.AES128CTR.ARM64Timing
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Reference (AES128Schedule)
open EthLib.Cryptography.Aes (cipher roundKey)

open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def encrypt4Scope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (encryptScheduleRegion s).Contains p ∨
    (∃ r : CtrRoutine, (⟨(r.program base).base, (r.program base).code.length⟩ : Region).Contains p) ∨
    (⟨literalAddress base, literals.size⟩ : Region).Contains p
  exclusive p := (encryptStackRegion s).Contains p ∨ (encryptDataRegion s).Contains p

structure Encrypt4Invocation (base : BitVec 64) where
  cpu : Arm64.State
  schedule : AES128Schedule
  regions : Encrypt4Regions cpu
  dataAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  scheduleAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  pc : cpu.pc = CtrRoutine.encrypt.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  returnOutside : ¬(bitsliceCodeRegion base .encrypt).Contains (cpu.readReg64 .lr)
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  fpcr : BitVec 32
  ownership : ∀ p, (encrypt4Scope base cpu).exclusive p → ¬(encrypt4Scope base cpu).shared p
  represented : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encrypt4Schedule cpu r) b = roundKey (Nr := 10) schedule r.val (by omega)

structure Encrypt4Result {base : BitVec 64} (call : Encrypt4Invocation base) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = 0#64
  abi : NativeReturn call.cpu out
  platform : RegisterFrame nativeSaved call.cpu out
  blocks : ∀ b : Fin 4, blockInWords (planeFrom out (encrypt4Input call.cpu)) b =
    cipher 10 call.schedule (blockInWords (planeFrom call.cpu (encrypt4Input call.cpu)) b)
  frame : ∀ p, (encrypt4Scope base call.cpu).protected p → ¬(encryptStackRegion call.cpu).Contains p →
    ¬(encryptDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem encrypt4_invocation_access {base : BitVec 64} (call : Encrypt4Invocation base) :
    EncryptFrameAccess call.cpu ∧ EncryptBodyAccess (encrypt4BodyEntry call.cpu) :=
  encrypt_access_of_regions base call.cpu call.regions call.pc call.live call.code call.literals

private theorem encrypt4_frame (s : Arm64.State) (regions : Encrypt4Regions s) (entry : EncryptFrameAccess s)
    (body : EncryptBodyAccess (encrypt4BodyEntry s)) (p : BitVec 64)
    (offStack : ¬(encryptStackRegion s).Contains p) (offData : ¬(encryptDataRegion s).Contains p) :
    (executeEncrypt4 s).mem.cells p = s.mem.cells p := by
  have outside : 384 ≤ (p - (s.sp - 384#64)).toNat :=
    caller_outside_delta _ (stackRegion_valid _ _ regions.available) p offStack
  have span (off size : Nat) (fit : off + size ≤ 384) :
      size ≤ (p - ((s.sp - 384#64) + BitVec.ofNat 64 off)).toNat :=
    region_store_delta _ _ _ _ _ fit outside
  obtain ⟨_, stack, _, _, data, _⟩ := encrypt4_entry_effect s entry
  have floor : sboxStack (encrypt4BodyEntry s) = s.sp - 384#64 := by
    rw [sboxStack, stack, encrypt4Frame, BitVec.sub_sub]
    rfl
  have mix : mixStack (encrypt4BodyEntry s) = (s.sp - 384#64) + 224#64 := by
    rw [mixStack, stack, encrypt4Frame, BitVec.sub_sub]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have saved : encrypt4Frame s = (s.sp - 384#64) + 288#64 := by
    unfold encrypt4Frame
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply encrypt4_cells s entry body _ (saved ▸ span 288 96 (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [data]
    exact caller_outside_delta _ regions.dataValid p offData
  · intro slot
    rw [sboxSlot, floor]
    exact span (64 * slot.val) 64 (by have := slot.isLt; omega)
  · rw [sboxSavedBase, floor]
    exact span 256 32 (by decide)
  · rw [mix]
    exact span 224 64 (by decide)

theorem encrypt4_serial_frame (s : Arm64.State) (regions : Encrypt4Regions s) (entry : EncryptFrameAccess s)
    (body : EncryptBodyAccess (encrypt4BodyEntry s)) (p : BitVec 64)
    (offStack : ¬(encryptStackRegion s).Contains p) (offData : ¬(encryptDataRegion s).Contains p) :
    (executeEncrypt4 s).mem.cells p = s.mem.cells p :=
  encrypt4_frame s regions entry body p offStack offData

def Encrypt4Invocation.Environment {base : BitVec 64} (call : Encrypt4Invocation base) :=
  BorrowEnvironment (encrypt4Scope base call.cpu) (fun _ => True)

set_option maxHeartbeats 2200000 in
private theorem encrypt4_owned {base : BitVec 64} (c : Encrypt4Invocation base) :
    ∀ e ∈ encrypt4Events c.cpu, CallAccess (encrypt4Scope base c.cpu) (observedAccessEvent e) := by
  let scope := encrypt4Scope base c.cpu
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
  let clipped : Encrypt4Invocation base :=
    { c with
      cpu := v
      code := code
      literals := literals
      regions := { c.regions with
        stackRead := fun p h => restrict_byte_read (.inr (.inl h)) (c.regions.stackRead p h)
        stackWrite := fun p h => restrict_byte_write (.inl h) (c.regions.stackWrite p h)
        scheduleRead := fun p h => restrict_byte_read (.inl (.inl h)) (c.regions.scheduleRead p h)
        dataRead := fun p h => restrict_byte_read (.inr (.inr h)) (c.regions.dataRead p h)
        dataWrite := fun p h => restrict_byte_write (.inr h) (c.regions.dataWrite p h) }
      represented := by
        intro r b
        have eq : encrypt4Schedule v r = encrypt4Schedule c.cpu r := by
          funext i
          exact Crypto.BlsFp6Mul.RISCV64.restricted_read64 scope _ _
        rw [eq]
        exact c.represented r b }
  have a := encrypt4_invocation_access clipped
  have b := encrypt4_invocation_access c
  have replay := encrypt4_native_observed base v a.1 a.2 c.pc c.live code
  have rights := replay.borrowed_accesses (view_scoped scope c.cpu.mem)
  have same := encrypt4_public_trace (s := v) (t := c.cpu) ⟨rfl, rfl, fun _ _ => rfl⟩ c.pc
    a.1 b.1 a.2 b.2 c.live c.live code c.code
  rwa [same] at rights

private theorem encrypt4_saved_frame (s out : Arm64.State)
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


attribute [local irreducible] executeEncrypt4 encrypt4Events

set_option maxRecDepth 8192 in
private theorem encrypt4_serial_facts {base} (c : Encrypt4Invocation base) :
    Encrypt4Result c (executeEncrypt4 c.cpu) := by
  let s := c.cpu
  obtain ⟨entry, body⟩ := encrypt4_invocation_access c
  have native := encrypt4_native_observed base s entry body c.pc c.live c.code
  have effect := encrypt4_execution_effect_with_status s entry body
  have saved := effect.2.2.2.2.2.1
  exact ⟨effect.1, ⟨effect.2.2.2.2.1, effect.2.2.1, effect.2.2.2.1.trans c.live, saved⟩,
    encrypt4_saved_frame s _ native.keeps_platform saved,
    fun b => encrypt4_block_ref s entry body c.schedule b (fun r => c.represented r b),
    fun p _ => encrypt4_frame s c.regions entry body p⟩

private theorem encrypt4_project {base} (call : Encrypt4Invocation base)
    (serial out : Arm64.State) (result : Encrypt4Result call serial)
    (projection : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (encrypt4Scope base call.cpu).protected serial.mem out.mem) :
    Encrypt4Result call out := by
  let s := call.cpu
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun state : Arm64.State => state.readReg64 r) projection).symm
  refine ⟨(reg _).trans result.status, ⟨(congrArg Arm64.State.pc projection).symm.trans result.abi.pc,
    (congrArg Arm64.State.sp projection).symm.trans result.abi.stack,
    (congrArg Arm64.State.status projection).symm.trans result.abi.running,
    fun i => (reg _).trans (result.abi.saved i)⟩, result.platform.of_projection projection, ?_, ?_⟩
  · intro b
    have words : planeFrom out (encrypt4Input s) = planeFrom serial (encrypt4Input s) := by
      funext i
      apply read64_eq_of_cells
      intro j
      have here := caller_region_contains_offset _ call.regions.dataValid (8 * i.val + j.val) (by
        change 8 * i.val + j.val < 64
        have := i.isLt
        have := j.isLt
        omega)
      apply (cells _ (.inr (.inr ?_))).symm
      simpa only [encryptDataRegion, planeAddress, BitVec.ofNat_add, BitVec.add_assoc] using here
    rw [words]
    exact result.blocks b
  · intro p owned stack data
    exact (cells p owned).symm.trans (result.frame p owned stack data)

set_option maxRecDepth 8192 in
theorem encrypt4_scheduled {base : BitVec 64} (call : Encrypt4Invocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (encrypt4Events call.cpu) out ∧
      (encrypt4Events call.cpu).length ≤ encrypt4Budget ∧ Encrypt4Result call out ∧
      ∀ e ∈ encrypt4Events call.cpu, CallAccess (encrypt4Scope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨entry, body⟩ := encrypt4_invocation_access call
  have native := encrypt4_native_observed base call.cpu entry body call.pc call.live call.code
  have rights := encrypt4_owned call
  obtain ⟨out, run, projection, cells⟩ := native.scheduled_owned env rights 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨out, run, encrypt4_event_bound call.cpu,
    encrypt4_project call _ _ (encrypt4_serial_facts call) projection cells, rights⟩

noncomputable def encrypt4Specification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := Encrypt4Invocation
  Environment := Encrypt4Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => encrypt4Scope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := fun tick state => env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := Encrypt4Result c out.cpu ∧ out.fpcr = c.fpcr
  stepBound _ := encrypt4Budget
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out.cpu ∧
    BitsliceFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out.cpu cost ∧
    BitsliceFramedSchedule base env 0 ⟨call.cpu, call.fpcr⟩ events out
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

namespace aes128_encrypt4

noncomputable def requirements : Stateless.Requirements := encrypt4Specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine encrypt4Specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := encrypt4_scheduled call env
    exact ⟨⟨out, call.fpcr⟩, _, ⟨ran, ran.bitslice_framed call.fpcr⟩, bound, ⟨result, rfl⟩, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := encrypt4_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := encrypt4_scheduled b envB
    have accessA := encrypt4_invocation_access a
    have accessB := encrypt4_invocation_access b
    have sameTrace := encrypt4_public_trace same a.pc accessA.1 accessB.1 accessA.2 accessB.2 a.live b.live a.code b.code
    rw [← sameTrace] at traceB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, encrypt4Events a.cpu, profile.traceCost (encrypt4Events a.cpu),
      ⟨traceA.costed profile, traceA.bitslice_framed a.fpcr⟩, ⟨traceB.costed profile, traceB.bitslice_framed b.fpcr⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

end aes128_encrypt4

theorem encrypt4_preserves_fpcr {base} (call : Encrypt4Invocation base) (env : call.Environment)
    (events out) (run : encrypt4Specification.scheduled call env events out) : out.fpcr = call.fpcr :=
  run.2.preservesFPCR
end Crypto.AES128CTR.ARM64
