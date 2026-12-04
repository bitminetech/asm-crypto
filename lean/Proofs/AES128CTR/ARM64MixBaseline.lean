import Proofs.AES128CTR.ARM64RegionsConformance
import Proofs.AES128CTR.ARM64Timing
import Proofs.AES128CTR.MixReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells savedRegister)
open Crypto.Reference (aes128Mix)

def mixScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (mixKeyRegion s).Contains p ∨
    (∃ r : CtrRoutine, (⟨r.address base, 4 * r.bytes.length⟩ : Region).Contains p) ∨
    (⟨literalAddress base, literals.size⟩ : Region).Contains p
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
  permissions : ScopedPermissions (mixScope base cpu) cpu.mem
  ownership : ∀ p, (mixScope base cpu).exclusive p → ¬(mixScope base cpu).shared p

def MixInvocation.Environment {base : BitVec 64} (call : MixInvocation base) :=
  BorrowEnvironment (mixScope base call.cpu) (fun _ => True)

def MixInvocation.reference {base : BitVec 64} (call : MixInvocation base) (block : Fin 4) :=
  aes128Mix (blockInPlanes (planeFrom call.cpu (mixBuffer call.cpu)) block)
    (blockInPlanes (planeFrom call.cpu (mixKeyBuffer call.cpu)) block) (mixColumnMode call.cpu)

structure MixResult {base : BitVec 64} (call : MixInvocation base) (out : Arm64.State) : Prop where
  abi : NativeReturn call.cpu out
  registers : RegisterFrame nativeSaved call.cpu out
  blocks : ∀ block, blockInPlanes (planeFrom out (mixBuffer call.cpu)) block = call.reference block
  frame : ∀ p, (mixScope base call.cpu).protected p → ¬(mixScratchRegion call.cpu).Contains p →
    ¬(mixDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem mix_caller_registers (s : Arm64.State) :
    ∀ i : Fin 12, (executeMix s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  intro i
  fin_cases i <;> exact (mix_register_frame s).regs _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem mix_scheduled {base : BitVec 64} (call : MixInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (mixEvents call.cpu) out ∧
      (mixEvents call.cpu).length ≤ 357 ∧ MixResult call out ∧
      ∀ e ∈ mixEvents call.cpu, CallAccess (mixScope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have access := mix_access_of_regions base s call.regions call.literals call.pc
  have run := mix_native_observed base s access call.pc call.live call.code
  obtain ⟨planes, stack, running, ret, frame, _, _⟩ := mix_execution_effect s access
  have abi : NativeReturn s (executeMix s) := ⟨ret, stack, running.trans call.live, mix_caller_registers s⟩
  have checked : ScopedReturn base (mixScope base s) s (executeMix s) (mixEvents s) :=
    ⟨run, run.borrowed_accesses call.permissions, abi⟩
  obtain ⟨out, scheduled, returned, cpu, cells⟩ := checked.scheduled call.permissions env
  refine ⟨out, scheduled, mix_event_bound s, ⟨returned, ?_, ?_, ?_⟩, checked.access⟩
  · have serial := mix_register_frame s
    refine ⟨fun r keep => ?_, ?_, ?_, ?_⟩
    · have same := congrArg (fun state : Arm64.State => state.readReg64 (.gpr r)) cpu
      exact (by simpa only [projection_read64] using same.symm :
        out.readReg64 (.gpr r) = (executeMix s).readReg64 (.gpr r)).trans (serial.regs r keep)
    · exact (congrArg Arm64.State.vregs cpu).symm.trans serial.vectors
    · exact (congrArg Arm64.State.fpsr cpu).symm.trans serial.fpsr
    · exact (congrArg Arm64.State.tpidrEl0 cpu).symm.trans serial.threadPointer
  · have same : planeFrom out (mixBuffer s) = planeFrom (executeMix s) (mixBuffer s) := by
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

def mixSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := MixInvocation
  Environment := MixInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => mixScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := MixResult
  stepBound _ := 357
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 1#5, 2#5, 30#5] a.cpu b.cpu

namespace aes128_mix

def requirements : Stateless.Requirements := mixSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine mixSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := mix_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := mix_scheduled a envA
    obtain ⟨outB, runB, _, _, _⟩ := mix_scheduled b envB
    have aAccess := mix_access_of_regions base a.cpu a.regions a.literals a.pc
    have bAccess := mix_access_of_regions base b.cpu b.regions b.literals b.pc
    have equalTrace := mix_public_trace same a.pc aAccess bAccess a.live b.live a.code b.code
    rw [← equalTrace] at runB
    exact ⟨outA, outB, mixEvents a.cpu, profile.traceCost (mixEvents a.cpu), runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

#print axioms equal

end aes128_mix
end Crypto.AES128CTR.ARM64
