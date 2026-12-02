import Proofs.AES128CTR.ARM64WrapperContract
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.ARM64Timing

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative EncodedByteList regionSlice regionSlice_inside)
open Crypto.Reference (ByteList aes128CtrRequired aes128CtrXor_size aes128Ctr_success aes128Ctr_too_small)
open Crypto.ChaCha20 (atByte)

private theorem count_of_input {base : BitVec 64} (call : WrapperInvocation base) :
    (inputCount call.cpu).toNat = call.input.bytes.size := by
  have valid := call.regions.inputValid
  have accessible := call.inputSize
  have layout := call.inputLayout
  unfold Region.Valid at valid
  unfold ByteList.WellFormed at layout
  change ((wrapperInputRegion call.cpu call.inputExtent).base).toNat + call.inputExtent ≤ 2 ^ 64 at valid
  have length : call.input.bytes.size < 2 ^ 64 := by omega
  change (call.cpu.mem.read64 (call.cpu.readReg64 .x2 + 16#64)).toNat = _
  rw [call.inputEncoding.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt length]

private theorem bytes_of_input {base : BitVec 64} (call : WrapperInvocation base) (i : Nat) (fit : i < call.input.bytes.size) :
    call.cpu.mem.read8 (atByte (wrapperSource call.cpu).base i) = call.input.bytes[i].toBitVec := by
  unfold atByte wrapperSource wrapperPayloadOffset
  rw [call.inputEncoding.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytes := call.inputEncoding.bytes ⟨i, fit⟩
  change call.cpu.mem.read8 (call.cpu.readReg64 .x2 + BitVec.ofNat 64 (call.input.offset + i)) =
    call.input.bytes[i]!.toBitVec at bytes
  rw [getElem!_pos call.input.bytes i fit] at bytes
  exact bytes

private theorem wrapper_budget_reject (n : Nat) : 27 ≤ wrapperSuccessBudget n := by
  unfold wrapperSuccessBudget
  omega

private theorem transported_wrapper_result {base : BitVec 64} (call : WrapperInvocation base) (serial out : Arm64.State)
    (candidate : WrapperResult call serial) (abi : NativeReturn call.cpu out)
    (projection : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn call.scope.protected serial.mem out.mem) : WrapperResult call out := by
  have register : out.readReg64 .x0 = serial.readReg64 .x0 := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 .x0) projection).symm
  refine ⟨abi, register.trans candidate.status, ?_, ?_⟩
  · intro value yielded
    obtain ⟨wellFormed, extent, encoded⟩ := candidate.output value yielded
    exact ⟨wellFormed, extent, encoded.preserved wellFormed extent call.regions.outputValid
      (fun p owned => (cells p (.inr (.inr owned))).symm)⟩
  · intro p owned stack output
    exact (cells p owned).symm.trans (candidate.frame p owned stack output)

private theorem wrapper_rejection_result {base : BitVec 64} (call : WrapperInvocation base) (serial : Arm64.State)
    (short : call.capacity < aes128CtrRequired call.input) (abi : NativeReturn call.cpu serial)
    (status : serial.readReg64 .x0 = 1#64)
    (outside : ∀ p, ¬(wrapperSavedRegion call.cpu).Contains p → serial.mem.cells p = call.cpu.mem.cells p) :
    WrapperResult call serial := by
  have ref : call.reference = (1, none) := aes128Ctr_too_small _ _ _ _ short
  refine ⟨abi, by rw [ref]; exact status, ?_, ?_⟩
  · intro value yielded
    rw [ref] at yielded
    contradiction
  · intro p _ off _
    apply outside
    intro here
    apply off
    have valid := Crypto.HMACSHA256.stackRegion_valid _ _ call.regions.available
    have eq : regionSlice (wrapperStackRegion call.cpu) 1328 96 = wrapperSavedRegion call.cpu :=
      Crypto.HMACSHA256.stackRegion_slice _ 1424 1328 96 (by decide)
    exact regionSlice_inside _ _ _ valid (by change _ ≤ 1424; decide) p (eq.symm ▸ here)

private theorem wrapper_success_result {base : BitVec 64} (call : WrapperInvocation base) (serial : Arm64.State)
    (room : aes128CtrRequired call.input ≤ call.capacity) (abi : NativeReturn call.cpu serial)
    (status : serial.readReg64 .x0 = 0#64)
    (capacity : serial.mem.read64 (call.cpu.readReg64 .x3) = outputCapacity call.cpu)
    (offset : serial.mem.read64 (call.cpu.readReg64 .x3 + 8#64) = 24#64)
    (count : serial.mem.read64 (call.cpu.readReg64 .x3 + 16#64) = inputCount call.cpu)
    (bytes : ∀ i (fit : i < call.input.bytes.size), serial.mem.read8 (atByte (wrapperTarget call.cpu).base i) =
      ((Crypto.Reference.aes128CtrXor (Crypto.Reference.aes128Expand call.key) call.counter call.input.bytes .full)[i]'(by
        rwa [aes128CtrXor_size])).toBitVec)
    (outside : ∀ p, ¬(wrapperStackRegion call.cpu).Contains p → ¬(wrapperWritten call.cpu).Contains p →
      serial.mem.cells p = call.cpu.mem.cells p) :
    WrapperResult call serial := by
  obtain ⟨output, refEq, layout, cap, position, payload⟩ := aes128Ctr_success call.key call.counter call.input call.capacity room
  have capBits : BitVec.ofNat 64 call.capacity = outputCapacity call.cpu := BitVec.ofNat_toNat _ _
  have countBits : BitVec.ofNat 64 call.input.bytes.size = inputCount call.cpu := by
    rw [← count_of_input call]
    exact BitVec.ofNat_toNat 64 _
  have resultBytes : output.bytes.size = call.input.bytes.size := by rw [payload, aes128CtrXor_size]
  have encoded : EncodedByteList serial.mem (call.cpu.readReg64 .x3) output := by
    refine ⟨by rw [cap, capBits]; exact capacity, by rw [position]; exact offset,
      by rw [resultBytes, countBits]; exact count, ?_⟩
    intro i
    have fit : i.val < call.input.bytes.size := by rw [← resultBytes]; exact i.isLt
    rw [position, BitVec.ofNat_add, ← BitVec.add_assoc]
    change serial.mem.read8 (atByte (wrapperTarget call.cpu).base i.val) = _
    let j := i.val
    let expected := Crypto.Reference.aes128CtrXor (Crypto.Reference.aes128Expand call.key) call.counter call.input.bytes .full
    have within : j < expected.size := by dsimp only [expected]; rwa [aes128CtrXor_size]
    rw [bytes j fit, ← getElem!_pos expected j within]
    exact congrArg (fun data : ByteArray => data[j]!.toBitVec) payload.symm
  have ref : call.reference = (0, some output) := refEq
  refine ⟨abi, by rw [ref]; exact status, ?_, ?_⟩
  · intro value yielded
    rw [ref] at yielded
    have eq : output = value := Option.some.inj yielded
    subst value
    have within : output.size ≤ call.outputExtent := by rw [cap]; exact call.regions.capacity
    exact ⟨layout, within, encoded⟩
  · intro p _ off unchanged
    have written : call.written = wrapperWritten call.cpu := by
      unfold WrapperInvocation.written wrapperWritten
      rw [if_neg (Nat.not_lt_of_le room), count_of_input call]
    exact outside p off (written ▸ unchanged)

attribute [local irreducible] rejectExecution wrapperRejectionEvents executeCtrSuccess wrapperSuccessEvents

set_option maxRecDepth 8192 in
private theorem wrapper_reject_serial {base : BitVec 64} (call : WrapperInvocation base)
    (short : call.capacity < aes128CtrRequired call.input) :
    ∃ serial, ScopedReturn base call.scope call.cpu serial (wrapperRejectionEvents call.cpu) ∧
      (wrapperRejectionEvents call.cpu).length ≤ call.bound ∧ WrapperResult call serial := by
  have short' : (outputCapacity call.cpu).toNat < 24 + (inputCount call.cpu).toNat := by
    rw [count_of_input call]
    exact short
  have header := wrapper_entry_of_regions call.regions call.outputHeader
  have checked := wrapper_rejection_observed_of_regions base call.cpu header short' call.pc call.live call.code call.permissions
  generalize rejectExecution call.cpu = serial at checked
  obtain ⟨replay, count, status, outside⟩ := checked
  have bound : (wrapperRejectionEvents call.cpu).length ≤ call.bound := by
    have bound := wrapper_budget_reject call.input.bytes.size
    change (wrapperRejectionEvents call.cpu).length ≤ wrapperSuccessBudget call.input.bytes.size
    rw [count]
    split <;> omega
  exact ⟨serial, replay, bound, wrapper_rejection_result call serial short replay.returns status outside⟩

set_option maxRecDepth 8192 in
private theorem wrapper_success_serial {base : BitVec 64} (call : WrapperInvocation base)
    (room : aes128CtrRequired call.input ≤ call.capacity) :
    ∃ serial, ScopedReturn base call.scope call.cpu serial (wrapperSuccessEvents call.cpu) ∧
      (wrapperSuccessEvents call.cpu).length ≤ call.bound ∧ WrapperResult call serial := by
  have room' : 24 + (inputCount call.cpu).toNat ≤ (outputCapacity call.cpu).toNat := by rw [count_of_input call]; exact room
  have checked := wrapper_success_of_regions base call.cpu call.regions call.key call.counter call.input.bytes room' call.keyEncoding
    (count_of_input call).symm (bytes_of_input call) call.counterEncoding call.pc call.live call.code call.literals call.permissions
  dsimp only at checked
  generalize executeCtrSuccess call.cpu = serial at checked
  obtain ⟨events, replay, same, bound, status, capacity, offset, count, bytes, outside⟩ := checked
  subst events
  have enough : (wrapperSuccessEvents call.cpu).length ≤ call.bound := by
    rw [count_of_input call] at bound
    exact bound
  exact ⟨serial, replay, enough, wrapper_success_result call serial room replay.returns status capacity offset count bytes outside⟩

private def wrapperEvents {base : BitVec 64} (call : WrapperInvocation base) : List InstructionObservation :=
  if call.capacity < aes128CtrRequired call.input then wrapperRejectionEvents call.cpu else wrapperSuccessEvents call.cpu

theorem wrapper_scheduled {base : BitVec 64} (call : WrapperInvocation base) (env : call.Environment) :
    ∃ out, CtrSchedule base env 0 call.cpu (wrapperEvents call) out ∧ (wrapperEvents call).length ≤ call.bound ∧
      WrapperResult call out ∧ ∀ e ∈ wrapperEvents call, CallAccess call.scope (observedAccessEvent e) := by
  have checked : ∃ serial, ScopedReturn base call.scope call.cpu serial (wrapperEvents call) ∧
      (wrapperEvents call).length ≤ call.bound ∧ WrapperResult call serial := by
    by_cases short : call.capacity < aes128CtrRequired call.input
    · simpa only [wrapperEvents, if_pos short] using wrapper_reject_serial call short
    · simpa only [wrapperEvents, if_neg short] using wrapper_success_serial call (Nat.le_of_not_lt short)
  obtain ⟨serial, native, bound, result⟩ := checked
  obtain ⟨out, scheduled, abi, projected, cells⟩ := native.scheduled call.permissions env
  exact ⟨out, scheduled, bound, transported_wrapper_result call serial out result abi projected cells, native.access⟩

structure SameWrapperPublic {base : BitVec 64} (a b : WrapperInvocation base) : Prop where
  native : WrapperPublic a.cpu b.cpu
  inputExtent : a.inputExtent = b.inputExtent
  outputExtent : a.outputExtent = b.outputExtent

private theorem wrapper_events_public {base : BitVec 64} (a b : WrapperInvocation base)
    (same : SameWrapperPublic a b) : wrapperEvents a = wrapperEvents b := by
  have cap : a.capacity = b.capacity := congrArg BitVec.toNat same.native.capacity
  have count : a.input.bytes.size = b.input.bytes.size :=
    (count_of_input a).symm.trans ((congrArg BitVec.toNat same.native.count).trans (count_of_input b))
  have required : aes128CtrRequired a.input = aes128CtrRequired b.input := congrArg (24 + ·) count
  by_cases short : a.capacity < aes128CtrRequired a.input
  · have shortB : b.capacity < aes128CtrRequired b.input := by rwa [← cap, ← required]
    simp only [wrapperEvents, if_pos short, if_pos shortB, wrapperRejectionEvents]
    rw [same.native.registers.pc, same.native.registers.stack,
      show a.cpu.readReg64 .lr = b.cpu.readReg64 .lr from same.native.registers.values 30#5 (by decide),
      show a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2 from same.native.registers.values 2#5 (by decide),
      show a.cpu.readReg64 .x3 = b.cpu.readReg64 .x3 from same.native.registers.values 3#5 (by decide),
      same.native.capacity, same.native.count]
  · have enough : 24 + (inputCount a.cpu).toNat ≤ (outputCapacity a.cpu).toNat := by
      rw [count_of_input a]
      exact Nat.le_of_not_lt short
    have shortB : ¬ b.capacity < aes128CtrRequired b.input := by rwa [← cap, ← required]
    simp only [wrapperEvents, if_neg short, if_neg shortB]
    have regions : WrapperSuccessRegions b.cpu a.inputExtent a.outputExtent := by
      rw [same.inputExtent, same.outputExtent]
      exact b.regions
    exact wrapper_success_public_of_regions a.regions regions a.key b.key same.native a.pc enough a.keyEncoding
      b.keyEncoding a.live b.live a.code b.code a.literals b.literals

def wrapperSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := WrapperInvocation
  Environment := WrapperInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := WrapperInvocation.scope
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := WrapperResult
  stepBound := WrapperInvocation.bound
  scheduled := fun {base} call env events out => CtrSchedule base env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env 0 call.cpu events out cost
  samePublic := SameWrapperPublic

namespace aes128_ctr

def requirements : Stateless.Requirements := wrapperSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine wrapperSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, allowed⟩ := wrapper_scheduled call env
    exact ⟨out, _, ran, bound, result, fun e present access picked =>
      (List.mem_singleton.mp picked).symm ▸ allowed e present⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, ranA, _, _, _⟩ := wrapper_scheduled a envA
    obtain ⟨outB, ranB, _, _, _⟩ := wrapper_scheduled b envB
    rw [← wrapper_events_public a b same] at ranB
    exact ⟨outA, outB, wrapperEvents a, profile.traceCost (wrapperEvents a), ranA.costed profile, ranB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end aes128_ctr
end Crypto.AES128CTR.ARM64
