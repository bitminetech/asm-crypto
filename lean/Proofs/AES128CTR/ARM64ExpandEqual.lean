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

def expandScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p := (expandCallKeyRegion s).Contains p ∨
    (∃ r : CtrRoutine, (⟨r.address base, 4 * r.bytes.length⟩ : Region).Contains p) ∨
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
  permissions : ScopedPermissions (expandScope base cpu) cpu.mem
  encoded : ∀ i : Fin 16, cpu.mem.read8 (atByte (cpu.readReg64 .x0) i.val) = key[i].toBitVec

structure ExpandResult {base : BitVec 64} (call : ExpandInvocation base) (out : Arm64.State) : Prop where
  abi : NativeReturn call.cpu out
  platform : RegisterFrame platformReserved call.cpu out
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

attribute [local irreducible] executeExpandCall expandEvents

set_option maxRecDepth 8192 in
theorem expand_scheduled {base : BitVec 64} (call : ExpandInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (expandEvents call.cpu) out ∧
      (expandEvents call.cpu).length ≤ expandBudget ∧ ExpandResult call out ∧
      ∀ e ∈ expandEvents call.cpu, CallAccess (expandScope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have access := expand_invocation_access call
  have native := expand_call_native_observed base s call.key access call.encoded call.pc call.live call.code
  have effect := expand_call_ref s call.key access call.encoded
  have frame := expand_frame call
  generalize executeExpandCall s = serial at native effect frame
  obtain ⟨schedule, pc, sp, running, saved, _⟩ := effect
  have replay : ScopedReturn base (expandScope base s) s serial (expandEvents s) :=
    ⟨native, native.borrowed_accesses call.permissions, ⟨pc, sp, running.trans call.live, saved⟩⟩
  obtain ⟨out, run, abi, projection, cells⟩ := replay.scheduled call.permissions env
  refine ⟨out, run, expand_event_bound s, ⟨abi, native.keeps_platform.of_projection projection, ?_, ?_⟩, replay.access⟩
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

def expandSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := ExpandInvocation
  Environment := ExpandInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => expandScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ExpandResult
  stepBound _ := expandBudget
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

namespace aes128_expand

def requirements : Stateless.Requirements := expandSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine expandSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := expand_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, traceA, _, _, _⟩ := expand_scheduled a envA
    obtain ⟨outB, traceB, _, _, _⟩ := expand_scheduled b envB
    have sameTrace := expand_call_public_trace a.key b.key same a.pc
      (expand_invocation_access a) (expand_invocation_access b)
      a.encoded b.encoded a.live b.live a.code b.code
    rw [← sameTrace] at traceB
    exact ⟨outA, outB, expandEvents a.cpu, profile.traceCost (expandEvents a.cpu),
      traceA.costed profile, traceB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_expand
end Crypto.AES128CTR.ARM64
