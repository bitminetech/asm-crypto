import Proofs.AES128CTR.ARM64RegionsConformance
import Proofs.AES128CTR.ARM64Timing
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Reference (AES128Schedule aes128CtrXor aes128CtrXor_size)
open Crypto.HMACSHA256 (BorrowedNative regionSlice stackRegion_slice stackRegion_valid regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem read64_eq_of_cells writeWords_outside)
open Crypto.ChaCha20 (atByte)
open EthLib.Cryptography.Aes (roundKey)

def xorScope (base : BitVec 64) (s : Arm64.State) : BorrowScope where
  shared p :=
    (ctrXorKeyRegion s).Contains p ∨ (ctrXorCounterRegion s).Contains p ∨ (ctrXorSourceRegion s).Contains p ∨
      (∃ r : CtrRoutine, (⟨r.address base, 4 * r.bytes.length⟩ : Region).Contains p) ∨
      (⟨literalAddress base, literals.size⟩ : Region).Contains p
  exclusive p := (ctrXorStackRegion s).Contains p ∨ (ctrXorTargetRegion s).Contains p

structure XorInvocation (base : BitVec 64) where
  cpu : Arm64.State
  input : ByteArray
  schedule : AES128Schedule
  regions : CtrXorRegions cpu
  pc : cpu.pc = CtrRoutine.xor.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  permissions : ScopedPermissions (xorScope base cpu) cpu.mem
  length : input.size = (cpu.readReg64 .x4).toNat
  inputEncoding : ∀ i (within : i < input.size), cpu.mem.read8 (atByte (cpu.readReg64 .x2) i) = input[i].toBitVec
  scheduleEncoding : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (planeFrom cpu (cpu.readReg64 .x0 + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) schedule r.val (by omega)
  mode : cpu.readReg64 .x5 = 0#64 ∨ cpu.readReg64 .x5 = 1#64

def XorInvocation.Environment {base : BitVec 64} (call : XorInvocation base) :=
  BorrowEnvironment (xorScope base call.cpu) (fun _ => True)

def XorInvocation.reference {base : BitVec 64} (call : XorInvocation base) :=
  let counter := Vector.ofFn (fun i : Fin 16 => UInt8.ofBitVec (call.cpu.mem.read8 (atByte (call.cpu.readReg64 .x1) i.val)))
  aes128CtrXor call.schedule counter call.input (xorModeArgument call.cpu)

structure XorResult {base : BitVec 64} (call : XorInvocation base) (out : Arm64.State) : Prop where
  abi : NativeReturn call.cpu out
  output : ∀ i (within : i < call.input.size),
    out.mem.read8 (atByte (call.cpu.readReg64 .x3) i) = (call.reference[i]'(by rwa [XorInvocation.reference, aes128CtrXor_size])).toBitVec
  frame : ∀ p, (xorScope base call.cpu).protected p → ¬(ctrXorStackRegion call.cpu).Contains p →
    ¬(ctrXorTargetRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 8192 in
private theorem xor_schedule_after_entry (base : BitVec 64) (call : XorInvocation base) :
    ∀ (r : Fin 11) (b : Fin 4),
      blockInPlanes (planeFrom (ctrXorEntry call.cpu) (ctrKeySlot (ctrXorEntry call.cpu) r)) b =
        roundKey (Nr := 10) call.schedule r.val (by omega) := by
  let s := call.cpu
  let ready := ctrXorEntry s
  have initial := ctr_xor_entry_effect s (xor_entry_access_of_regions s call.regions)
  obtain ⟨_, key, _, _, _, _, memory, _, _, _⟩ := initial
  intro r b
  have same : planeFrom ready (ctrKeySlot ready r) = planeFrom s (s.readReg64 .x0 + BitVec.ofNat 64 (64 * r.val)) := by
    unfold ctrKeySlot planeFrom
    rw [show ready.readReg64 .x19 = _ from key, show ready.mem = _ from memory]
    funext i
    apply read64_eq_of_cells
    intro j
    let off := 64 * r.val + 8 * i.val + j.val
    have fit : off < (ctrXorKeyRegion s).bytes := by
      have := r.isLt; have := i.isLt; have := j.isLt
      change 64 * r.val + 8 * i.val + j.val < 704
      omega
    have here := caller_region_contains_offset _ call.regions.keyValid off fit
    have valid : (ctrXorStackRegion s).Valid := stackRegion_valid _ _ call.regions.available
    let saved := regionSlice (ctrXorStackRegion s) 448 96
    have stack : saved.Valid := regionSlice_valid _ _ _ valid (by change _ ≤ 544; decide)
    have apart := caller_outside_delta saved stack ((ctrXorKeyRegion s).base + BitVec.ofNat 64 off)
      (fun h => call.regions.keyApartFromStack _ ⟨regionSlice_inside _ _ _ valid (by change _ ≤ 544; decide) _ h, here⟩)
    have savedBase : saved.base = s.sp - 96#64 := congrArg Region.base (stackRegion_slice s.sp 544 448 96 (by decide))
    rw [savedBase] at apart
    simp only [frameMem, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact writeWords_outside _ _ _ 12 _ (by simpa only [off, Nat.add_assoc] using apart)
  rw [same]
  exact call.scheduleEncoding r b

attribute [local irreducible] executeCtrXor ctrXorEvents

set_option maxRecDepth 8192 in
theorem xor_scheduled {base : BitVec 64} (call : XorInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (ctrXorEvents call.cpu) out ∧
      (ctrXorEvents call.cpu).length ≤ ctrXorBudget call.input.size ∧ XorResult call out ∧
      ∀ e ∈ ctrXorEvents call.cpu, CallAccess (xorScope base call.cpu) (observedAccessEvent e) := by
  have checked := ctr_xor_of_regions base call.cpu call.regions call.schedule call.input (xor_schedule_after_entry base call)
    call.length call.inputEncoding call.pc call.live call.code call.literals call.permissions
  dsimp only at checked
  generalize executeCtrXor call.cpu = serial at checked
  obtain ⟨replay, count, bytes, frame⟩ := checked
  obtain ⟨out, path, abi, _, memory⟩ := replay.scheduled call.permissions env
  refine ⟨out, path, ?_, ⟨abi, ?_, ?_⟩, replay.access⟩
  · rw [call.length]; exact count
  · intro i fit
    have valid := caller_region_contains_offset _ call.regions.targetValid i (by
      change i < (call.cpu.readReg64 .x4).toNat
      rwa [← call.length])
    have agree := memory (atByte (call.cpu.readReg64 .x3) i) (.inr (.inr valid))
    have same : out.mem.read8 (atByte (call.cpu.readReg64 .x3) i) = serial.mem.read8 (atByte (call.cpu.readReg64 .x3) i) :=
      read8_of_cell _ agree.symm
    rw [same, bytes i fit]
    unfold XorInvocation.reference
    simp only [readCounter_block, atByte]
  · intro p owned stack target
    exact (memory p owned).symm.trans (frame p stack target)

def xorSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := XorInvocation
  Environment := XorInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => xorScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := XorResult
  stepBound call := ctrXorBudget call.input.size
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 30#5] a.cpu b.cpu

namespace aes128_ctr_xor

def requirements : Stateless.Requirements := xorSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine xorSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := xor_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e hit access selected =>
      (List.mem_singleton.mp selected).symm ▸ rights e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := xor_scheduled a envA
    obtain ⟨outB, runB, _, _, _⟩ := xor_scheduled b envB
    have aAccess := ctr_xor_access_of_regions base a.cpu a.regions a.pc a.live a.code a.literals
    have bAccess := ctr_xor_access_of_regions base b.cpu b.regions b.pc b.live b.code b.literals
    have equalTrace := ctr_xor_public_trace same a.pc aAccess bAccess a.live b.live a.code b.code
    rw [← equalTrace] at runB
    exact ⟨outA, outB, ctrXorEvents a.cpu, profile.traceCost (ctrXorEvents a.cpu), runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_ctr_xor
end Crypto.AES128CTR.ARM64
