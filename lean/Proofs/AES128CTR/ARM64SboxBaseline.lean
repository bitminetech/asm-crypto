import Proofs.AES128CTR.ARM64EncryptRegions
import Proofs.AES128CTR.ARM64SboxABI
import Proofs.AES128CTR.ARM64Timing
import Proofs.AES128CTR.SboxReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)

def sboxScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := ∃ r : CtrRoutine, (⟨r.address base, 4 * r.bytes.length⟩ : Region).Contains p
  exclusive p := (sboxStackRegion s).Contains p ∨ (sboxDataRegion s).Contains p

structure SboxInvocation (base : BitVec 64) where
  cpu : Arm64.State
  regions : SboxRegions cpu
  dataAligned : (sboxBuffer cpu).toNat % 8 = 0
  pc : cpu.pc = CtrRoutine.sbox.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  permissions : ScopedPermissions (sboxScope base cpu) cpu.mem

def SboxInvocation.Environment {base : BitVec 64} (call : SboxInvocation base) :=
  BorrowEnvironment (sboxScope base call.cpu) (fun _ => True)

structure SboxCallResult {base : BitVec 64} (call : SboxInvocation base) (out : Arm64.State) : Prop where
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
  obtain ⟨out, path, cpu, memory⟩ := run.scheduled env call.permissions 0 s rfl (fun _ _ => rfl)
  obtain ⟨value, stack, live, ret, _⟩ := sbox_execution_effect s access
  have registers := sbox_register_frame s access
  have read (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  refine ⟨out, path, ⟨(congrArg Arm64.State.pc cpu).symm.trans ret,
    (congrArg Arm64.State.sp cpu).symm.trans stack,
    (congrArg Arm64.State.status cpu).symm.trans (live.trans call.live),
    ⟨fun r kept => (read _).trans (registers.regs r kept),
      (congrArg Arm64.State.vregs cpu).symm.trans registers.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans registers.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans registers.threadPointer⟩, ?_, ?_⟩, run.borrowed_accesses call.permissions⟩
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

def sboxSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := SboxInvocation
  Environment := SboxInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => sboxScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := SboxCallResult
  stepBound _ := sboxBudget
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 30#5] a.cpu b.cpu

namespace aes128_sbox

def requirements : Stateless.Requirements := sboxSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine sboxSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, result, rights⟩ := sbox_scheduled call env
    exact ⟨out, _, ran, (sbox_event_count _).le, result, fun e hit event selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _⟩ := sbox_scheduled a envA
    obtain ⟨outB, runB, _, _⟩ := sbox_scheduled b envB
    have equalTrace := sbox_public_trace base a.cpu b.cpu (sbox_access_of_regions _ a.regions)
      (sbox_access_of_regions _ b.regions) same a.pc a.live b.live a.code b.code
    rw [← equalTrace] at runB
    exact ⟨outA, outB, _, _, runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_sbox
end Crypto.AES128CTR.ARM64
