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

def encrypt4Scope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (encryptScheduleRegion s).Contains p ∨
    (∃ r : CtrRoutine, (⟨r.address base, 4 * r.bytes.length⟩ : Region).Contains p) ∨
    (⟨literalAddress base, literals.size⟩ : Region).Contains p
  exclusive p := (encryptStackRegion s).Contains p ∨ (encryptDataRegion s).Contains p

structure Encrypt4Invocation (base : BitVec 64) where
  cpu : Arm64.State
  schedule : AES128Schedule
  regions : Encrypt4Regions cpu
  scheduleAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  pc : cpu.pc = CtrRoutine.encrypt.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (encrypt4Scope base cpu) cpu.mem
  represented : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (encrypt4Schedule cpu r) b = roundKey (Nr := 10) schedule r.val (by omega)

structure Encrypt4Result {base : BitVec 64} (call : Encrypt4Invocation base) (out : Arm64.State) : Prop where
  abi : NativeReturn call.cpu out
  platform : RegisterFrame platformReserved call.cpu out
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

attribute [local irreducible] executeEncrypt4 encrypt4Events

set_option maxRecDepth 8192 in
theorem encrypt4_scheduled {base : BitVec 64} (call : Encrypt4Invocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (encrypt4Events call.cpu) out ∧
      (encrypt4Events call.cpu).length ≤ encrypt4Budget ∧ Encrypt4Result call out ∧
      ∀ e ∈ encrypt4Events call.cpu, CallAccess (encrypt4Scope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  obtain ⟨entry, body⟩ := encrypt4_invocation_access call
  have native := encrypt4_native_observed base s entry body call.pc call.live call.code
  have effect := encrypt4_execution_effect s entry body
  have frame := encrypt4_frame s call.regions entry body
  have reference (b : Fin 4) := encrypt4_block_ref s entry body call.schedule b (fun r => call.represented r b)
  generalize executeEncrypt4 s = serial at native effect frame reference
  obtain ⟨_, sp, running, pc, saved, _⟩ := effect
  have replay : ScopedReturn base (encrypt4Scope base s) s serial (encrypt4Events s) :=
    ⟨native, native.borrowed_accesses call.permissions, ⟨pc, sp, running.trans call.live, saved⟩⟩
  obtain ⟨out, run, abi, projection, cells⟩ := replay.scheduled call.permissions env
  refine ⟨out, run, encrypt4_event_bound s, ⟨abi, native.keeps_platform.of_projection projection, ?_, ?_⟩, replay.access⟩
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
    exact reference b
  · intro p owned stack data
    exact (cells p owned).symm.trans (frame p stack data)

def encrypt4Specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Encrypt4Invocation
  Environment := Encrypt4Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => encrypt4Scope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Encrypt4Result
  stepBound _ := encrypt4Budget
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

namespace aes128_encrypt4

def requirements : Stateless.Requirements := encrypt4Specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine encrypt4Specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := encrypt4_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := encrypt4_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := encrypt4_scheduled b envB
    have accessA := encrypt4_invocation_access a
    have accessB := encrypt4_invocation_access b
    have sameTrace := encrypt4_public_trace same a.pc accessA.1 accessB.1 accessA.2 accessB.2 a.live b.live a.code b.code
    rw [← sameTrace] at traceB
    exact ⟨outA, outB, encrypt4Events a.cpu, profile.traceCost (encrypt4Events a.cpu),
      traceA.costed profile, traceB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_encrypt4
end Crypto.AES128CTR.ARM64
