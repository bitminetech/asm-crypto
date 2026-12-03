import Proofs.AES128CTR.RISCV64WrapperContract
import Proofs.HMACSHA256.BorrowedNative
import Proofs.AES128CTR.RISCV64SailImages

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlice_subset stackRegion_valid)
open Crypto.RISCV64 (CPU Access memoryEvent BorrowAgreement)
open Crypto.Reference (ByteList aes128CtrRequired aes128CtrXor_size aes128Ctr_success aes128Ctr_too_small)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20 (atByte)

private theorem count_of_input {base : BitVec 64} (c : WrapperInvocation base) :
    (wrapperInputCount c.cpu).toNat = c.input.bytes.size := by
  have valid := c.regions.entry.inputValid
  have extent := c.inputSize
  have layout := c.inputLayout
  change (wrapperInputRegion c.cpu c.inputExtent).base.toNat + c.inputExtent ≤ 2 ^ 64 at valid
  unfold ByteList.WellFormed at layout
  have bounded : c.input.bytes.size < 2 ^ 64 := by omega
  change (c.cpu.mem.read64 (c.cpu.reg 12#5 + 16#64)).toNat = _
  rw [c.inputEncoding.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

private theorem bytes_of_input {base : BitVec 64} (c : WrapperInvocation base) (i : Nat) (fit : i < c.input.bytes.size) :
    c.cpu.mem.read8 (atByte (wrapperSource c.cpu) i) = c.input.bytes[i].toBitVec := by
  unfold wrapperSource atByte
  rw [c.inputEncoding.offset, BitVec.add_comm (BitVec.ofNat 64 c.input.offset), BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytes := c.inputEncoding.bytes ⟨i, fit⟩
  change c.cpu.mem.read8 (c.cpu.reg 12#5 + BitVec.ofNat 64 (c.input.offset + i)) = c.input.bytes[i]!.toBitVec at bytes
  rw [getElem!_pos c.input.bytes i fit] at bytes
  exact bytes

private theorem reject_result {base : BitVec 64} (c : WrapperInvocation base) (s : CPU)
    (short : c.capacity < aes128CtrRequired c.input) (r : WrapperRejectionResult c.cpu s)
    {events : List (List Access)} (run : CtrNativeRun base c.cpu events s) : WrapperResult c s := by
  have ref : c.reference = (1, none) := aes128Ctr_too_small _ _ _ _ short
  refine ⟨r.link, r.stack, r.registers, run.keeps_platform_register c.code, by rw [ref]; exact r.status, ?_, ?_⟩
  · intro value impossible
    rw [ref] at impossible
    contradiction
  · intro p _ off _
    exact r.frame p (wrapper_saved_limit c.cpu (stackRegion_valid _ _ c.regions.expand.available) p off)

private theorem success_footprint {base : BitVec 64} (c : WrapperInvocation base)
    (room : aes128CtrRequired c.input ≤ c.capacity) (p : BitVec 64)
    (off : ¬(wrapperAllocation c.cpu).Contains p) (unchanged : ¬c.written.Contains p) :
    OutsideWrapperIO c.cpu p ∧ 104 ≤ (p - Crypto.Poly1305.RISCV64.savedBase c.cpu).toNat ∧
      c.input.bytes.size ≤ (p - wrapperTarget c.cpu).toNat := by
  have stack := stackRegion_valid _ _ c.regions.expand.available
  have table := allocation_outside_slice c.cpu stack p off 672 704 (by decide)
  rw [wrapper_table_base] at table
  have fit : 24 + c.input.bytes.size ≤ c.outputExtent := room.trans c.regions.capacity
  let output := wrapperOutputRegion c.cpu c.outputExtent
  have written : c.written = regionSlice output 8 (16 + c.input.bytes.size) := by
    unfold WrapperInvocation.written
    rw [if_neg (Nat.not_lt_of_le room)]
    rfl
  have valid := c.regions.entry.outputValid
  have header : 16 ≤ (p - wrapperHeaderBase c.cpu).toNat := by
    apply caller_outside_delta (regionSlice output 8 16) (regionSlice_valid _ _ _ valid (by change _ ≤ c.outputExtent; omega))
    intro h
    apply unchanged
    rw [written]
    exact regionSlice_subset output 8 16 8 (16 + c.input.bytes.size) valid (by decide) (by omega)
      (by change _ ≤ c.outputExtent; omega) p h
  have payload : c.input.bytes.size ≤ (p - wrapperTarget c.cpu).toNat := by
    apply caller_outside_delta (regionSlice output 24 c.input.bytes.size) (regionSlice_valid _ _ _ valid fit)
    intro h
    apply unchanged
    rw [written]
    exact regionSlice_subset output 24 c.input.bytes.size 8 (16 + c.input.bytes.size) valid (by decide) (by omega)
      (by change _ ≤ c.outputExtent; omega) p h
  exact ⟨⟨table, wrapper_work_limit c.cpu stack p off, header⟩, wrapper_saved_limit c.cpu stack p off, payload⟩

set_option maxRecDepth 8192 in
private theorem success_result {base : BitVec 64} (c : WrapperInvocation base) (s : CPU)
    (room : aes128CtrRequired c.input ≤ c.capacity) (r : WrapperSuccessResult c.cpu s c.key c.input.bytes) :
    ∀ {events : List (List Access)}, CtrNativeRun base c.cpu events s → WrapperResult c s := by
  intro events run
  obtain ⟨output, refEq, layout, cap, position, payload⟩ := aes128Ctr_success c.key c.counter c.input c.capacity room
  have capBits : BitVec.ofNat 64 c.capacity = wrapperOutputCapacity c.cpu := BitVec.ofNat_toNat _ _
  have countBits : BitVec.ofNat 64 c.input.bytes.size = wrapperInputCount c.cpu := by
    rw [← count_of_input c]
    exact BitVec.ofNat_toNat _ _
  have outputLength : output.bytes.size = c.input.bytes.size := by rw [payload, aes128CtrXor_size]
  have counter : (readCounter c.cpu.mem (c.cpu.reg 11#5)).block = c.counter := readCounter_block _ _
  have encoded : EncodedByteList s.mem (c.cpu.reg 13#5) output := by
    refine ⟨by rw [cap, capBits]; exact r.capacity, by rw [position]; exact r.offset,
      by rw [outputLength, countBits]; exact r.count, ?_⟩
    intro i
    let j := i.val
    have fit : j < c.input.bytes.size := by rw [← outputLength]; exact i.isLt
    rw [position, BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.mem.read8 (atByte (wrapperTarget c.cpu) j) = _
    have byte := r.payload j fit
    dsimp only at byte
    rw [counter] at byte
    let expected := Crypto.Reference.aes128CtrXor (Crypto.Reference.aes128Expand c.key) c.counter c.input.bytes .full
    have within : j < expected.size := by dsimp only [expected]; rwa [aes128CtrXor_size]
    rw [byte, ← getElem!_pos expected j within]
    exact congrArg (fun b : ByteArray => b[j]!.toBitVec) payload.symm
  have ref : c.reference = (0, some output) := refEq
  refine ⟨r.link, r.stack, r.registers, run.keeps_platform_register c.code, by rw [ref]; exact r.status, ?_, ?_⟩
  · intro value h
    rw [ref] at h
    obtain rfl : output = value := Option.some.inj h
    exact ⟨layout, by rw [cap]; exact c.regions.capacity, encoded⟩
  · intro p _ off unchanged
    obtain ⟨frame, saved, target⟩ := success_footprint c room p off unchanged
    exact r.memory p frame saved target

private theorem transport_result {base : BitVec 64} (c : WrapperInvocation base) (serial out : CPU)
    (same : BorrowAgreement c.scope.protected serial out) (r : WrapperResult c serial) : WrapperResult c out := by
  have reg (x : Crypto.RISCV64.Reg) : out.reg x = serial.reg x := by unfold CPU.reg; rw [same.registers]
  refine ⟨same.pc.symm.trans r.returns, (reg _).trans r.stack, fun i => (reg _).trans (r.saved i),
    fun x platform => (reg x).trans (r.platform x platform), (reg _).trans r.status, ?_, ?_⟩
  · intro value h
    obtain ⟨layout, fit, encoded⟩ := r.output value h
    exact ⟨layout, fit, encoded.preserved layout fit c.regions.entry.outputValid
      (fun p here => (same.memory p (.inr (.inr here))).symm)⟩
  · intro p owned stack output
    exact (same.memory p owned).symm.trans (r.frame p owned stack output)

private def wrapperEvents {base : BitVec 64} (c : WrapperInvocation base) : List (List Access) :=
  if c.capacity < aes128CtrRequired c.input then wrapperRejectEvents c.cpu else wrapperSuccessEvents c.cpu

attribute [local irreducible] executeCtrReject executeCtrSuccess wrapperReady ctrXorStart wrapperSuccessEvents wrapperRejectEvents

set_option maxRecDepth 8192 in
private theorem wrapper_success_budget {base : BitVec 64} (c : WrapperInvocation base)
    (room : 24 + (wrapperInputCount c.cpu).toNat ≤ (wrapperOutputCapacity c.cpu).toNat)
    (access : WrapperSuccessAccess c.cpu c.key) :
    55 + expandBudget + wrapperXorBudget c.cpu = c.bound := by
  let call := wrapperReady c.cpu
  have setup := wrapper_ready_effect base c.cpu c.key c.pc c.aligned room access.setup c.keyEncoding
  have entry := ctr_xor_entry_effect base call setup.pc access.helper.counter
  have length : ctrRemaining (ctrXorStart call) = c.input.bytes.size :=
    (congrArg BitVec.toNat (entry.count.trans setup.count)).trans (count_of_input c)
  unfold wrapperXorBudget WrapperInvocation.bound ctrBatches
  rw [length]

set_option maxRecDepth 8192 in
private theorem wrapper_serial {base : BitVec 64} (c : WrapperInvocation base) :
    ∃ serial, CtrNativeRun base c.cpu (wrapperEvents c) serial ∧
      (wrapperEvents c).length ≤ c.bound ∧ WrapperResult c serial := by
  by_cases short : c.capacity < aes128CtrRequired c.input
  · have short' : (wrapperOutputCapacity c.cpu).toNat < 24 + (wrapperInputCount c.cpu).toNat := by
      rw [count_of_input c]
      exact short
    have checked := wrapper_reject_observed base c.cpu c.regions.entry c.pc c.link short' c.code c.executable
    generalize executeCtrReject c.cpu = serial at checked
    obtain ⟨run, size, r⟩ := checked
    rw [wrapperEvents, if_pos short]
    refine ⟨serial, run, ?_, reject_result c serial short r run⟩
    unfold WrapperInvocation.bound
    rw [size]
    split <;> omega
  · have room : aes128CtrRequired c.input ≤ c.capacity := Nat.le_of_not_lt short
    have room' : 24 + (wrapperInputCount c.cpu).toNat ≤ (wrapperOutputCapacity c.cpu).toNat := by
      rw [count_of_input c]
      exact room
    have access := wrapper_success_access_of_regions base c.cpu c.regions c.key c.pc c.aligned room' c.keyEncoding c.literals
    have checked := wrapper_success_replay_of_regions base c.cpu c.key c.input.bytes c.regions.entry c.regions.expand
      c.regions.capacity c.regions.outputWrite c.pc c.aligned c.link room' (count_of_input c).symm c.keyEncoding
      (bytes_of_input c) access c.regions.xor c.code c.executable
    generalize executeCtrSuccess c.cpu = serial at checked
    obtain ⟨run, size, r⟩ := checked
    rw [wrapperEvents, if_neg short]
    rw [wrapper_success_budget c room' access] at size
    exact ⟨serial, run, size, success_result c serial room r run⟩

theorem wrapper_scheduled {base : BitVec 64} (c : WrapperInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 c.cpu (wrapperEvents c) out ∧
      (wrapperEvents c).length ≤ c.bound ∧ WrapperResult c out ∧
      ∀ e ∈ wrapperEvents c, ∀ a ∈ e, CallAccess c.scope (memoryEvent a) := by
  obtain ⟨serial, native, size, r⟩ := wrapper_serial c
  obtain ⟨out, run, same, allowed⟩ := native.scheduled_borrowed c.permissions env
    (fun _ here => .inl (.inr (.inr (.inr (.inl here)))))
  exact ⟨out, run, size, transport_result c serial out same r, allowed⟩

set_option maxRecDepth 8192 in
private theorem wrapper_trace_public {base : BitVec 64} (a b : WrapperInvocation base)
    (same : WrapperPublic a.cpu b.cpu) : wrapperEvents a = wrapperEvents b := by
  have capacity : a.capacity = b.capacity := congrArg BitVec.toNat same.capacity
  have size : a.input.bytes.size = b.input.bytes.size :=
    (count_of_input a).symm.trans ((congrArg BitVec.toNat same.count).trans (count_of_input b))
  have required : aes128CtrRequired a.input = aes128CtrRequired b.input := congrArg (24 + ·) size
  by_cases short : a.capacity < aes128CtrRequired a.input
  · have other : b.capacity < aes128CtrRequired b.input := by rwa [← capacity, ← required]
    rw [wrapperEvents, wrapperEvents, if_pos short, if_pos other]
    apply wrapper_rejection_public_trace base same a.pc
    · exact wrapper_header_read_of_regions a.regions.entry
    · exact wrapper_header_read_of_regions b.regions.entry
    · rw [count_of_input a]; exact short
  · have other : ¬ b.capacity < aes128CtrRequired b.input := by rwa [← capacity, ← required]
    rw [wrapperEvents, wrapperEvents, if_neg short, if_neg other]
    have aRoom : 24 + (wrapperInputCount a.cpu).toNat ≤ (wrapperOutputCapacity a.cpu).toNat := by
      rw [count_of_input a]; exact Nat.le_of_not_lt short
    have bRoom : 24 + (wrapperInputCount b.cpu).toNat ≤ (wrapperOutputCapacity b.cpu).toNat := by
      rw [count_of_input b]; exact Nat.le_of_not_lt other
    have accessA := wrapper_success_access_of_regions base a.cpu a.regions a.key a.pc a.aligned aRoom a.keyEncoding a.literals
    have accessB := wrapper_success_access_of_regions base b.cpu b.regions b.key b.pc b.aligned bRoom b.keyEncoding b.literals
    exact wrapper_success_public_trace base same a.pc a.aligned aRoom a.key b.key a.input.bytes b.input.bytes
      (count_of_input a).symm (count_of_input b).symm a.keyEncoding b.keyEncoding (bytes_of_input a) (bytes_of_input b) accessA accessB

private theorem sail_execution {base : BitVec 64} (call : WrapperInvocation base)
    (env : call.Environment) {events : List (List Access)} {out : CPU}
    (run : CtrScheduledRun base env.schedule 0 call.cpu events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a)) :
    call.platform.Execution env events out :=
  call.platform.execute call.code run (fun _ h => .inl (.inr (.inr (.inr (.inl h))))) rights

def wrapperSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := WrapperInvocation
  Environment := WrapperInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := WrapperInvocation.scope
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := WrapperResult
  stepBound := WrapperInvocation.bound
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.Execution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.Execution env events out
  samePublic a b := WrapperPublic a.cpu b.cpu ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace aes128_ctr

def requirements : Stateless.Requirements := wrapperSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine wrapperSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, run, bound, result, rights⟩ := wrapper_scheduled call env
    refine ⟨out, _, ⟨run,sail_execution call env run rights⟩, bound, result, ?_⟩
    intro e present action picked
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp picked
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, rightsA⟩ := wrapper_scheduled a envA
    obtain ⟨outB, runB, _, _, rightsB⟩ := wrapper_scheduled b envB
    have sailA := sail_execution a envA runA rightsA
    have sailB := sail_execution b envB runB rightsB
    rw [← wrapper_trace_public a b same.1] at runB sailB
    exact ⟨outA, outB, wrapperEvents a, profile.traceCost (wrapperEvents a), ⟨runA.costed profile,sailA⟩, ⟨runB.costed profile,sailB⟩⟩
  · intro base call env profile events out cost path
    exact ⟨path.1.erase,path.2⟩

end aes128_ctr
end Crypto.AES128CTR.RISCV64
