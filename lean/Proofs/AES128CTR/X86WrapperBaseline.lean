import Proofs.AES128CTR.X86WrapperContract
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlice_subset)
open Crypto.X86_64 (byteView byteView_read byteView_read64 Event ReportedAccess)
open Crypto.Reference (ByteList aes128CtrRequired aes128CtrXor_size aes128Ctr_success aes128Ctr_too_small)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20 (atByte)

private theorem count_of_input {base : Val} (c : WrapperInvocation base) :
    (wrapperInputCount c.cpu).toNat = c.input.bytes.size := by
  have valid := c.regions.grants.entry.inputValid
  have extent := c.inputSize
  have layout := c.inputLayout
  change (wrapperInputRegion c.cpu c.inputExtent).base.toNat + c.inputExtent ≤ 2 ^ 64 at valid
  unfold ByteList.WellFormed at layout
  have bounded : c.input.bytes.size < 2 ^ 64 := by omega
  change (c.cpu.mem.readSize .q (c.cpu.regs.get .rdx + 16#64)).toNat = _
  rw [byteView_read64, c.inputEncoding.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]

private theorem bytes_of_input {base : Val} (c : WrapperInvocation base) (i : Nat) (fit : i < c.input.bytes.size) :
    c.cpu.mem.read (atByte (wrapperSource c.cpu) i) = c.input.bytes[i].toBitVec := by
  unfold wrapperSource atByte
  rw [byteView_read64, c.inputEncoding.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytes := c.inputEncoding.bytes ⟨i, fit⟩
  change c.cpu.mem.read (c.cpu.regs.get .rdx + BitVec.ofNat 64 (c.input.offset + i)) = c.input.bytes[i]!.toBitVec at bytes
  rw [getElem!_pos c.input.bytes i fit] at bytes
  exact bytes

private theorem reject_result {base : Val} (c : WrapperInvocation base) (s : Cpu)
    (short : c.capacity < aes128CtrRequired c.input) (r : WrapperRejectionResult c.cpu s) : WrapperResult c s := by
  have ref : c.reference = (1, none) := aes128Ctr_too_small _ _ _ _ short
  refine ⟨r.link, r.stack, r.live, r.registers, by rw [ref]; exact r.status, ?_, ?_⟩
  · intro value impossible
    rw [ref] at impossible
    contradiction
  · intro p _ off _
    exact r.frame p (wrapper_saved_outside c.regions p off)

private theorem success_footprint {base : Val} (c : WrapperInvocation base)
    (room : aes128CtrRequired c.input ≤ c.capacity) (p : BitVec 64)
    (off : ¬(wrapperAllocation c.cpu).Contains p) (unchanged : ¬c.written.Contains p) :
    OutsideWrapperIO c.cpu p ∧ 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase c.cpu).toNat ∧
      c.input.bytes.size ≤ (p - wrapperTarget c.cpu).toNat := by
  have fit : 24 + c.input.bytes.size ≤ c.outputExtent := room.trans c.regions.grants.outputCapacity
  let output := wrapperOutputRegion c.cpu c.outputExtent
  have written : c.written = regionSlice output 8 (16 + c.input.bytes.size) := by
    unfold WrapperInvocation.written
    rw [if_neg (Nat.not_lt_of_le room)]
    rfl
  have valid := c.regions.grants.entry.outputValid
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
  obtain ⟨io, saved⟩ := wrapper_io_outside c.regions p off header
  exact ⟨io, saved, payload⟩

set_option maxRecDepth 8192 in
private theorem success_result {base : Val} (c : WrapperInvocation base) (s : Cpu)
    (room : aes128CtrRequired c.input ≤ c.capacity) (r : WrapperSuccessResult c.cpu s c.key c.input.bytes) :
    WrapperResult c s := by
  obtain ⟨output, refEq, layout, cap, position, payload⟩ := aes128Ctr_success c.key c.counter c.input c.capacity room
  have capBits : BitVec.ofNat 64 c.capacity = wrapperOutputCapacity c.cpu := BitVec.ofNat_toNat _ _
  have countBits : BitVec.ofNat 64 c.input.bytes.size = wrapperInputCount c.cpu := by
    rw [← count_of_input c]
    exact BitVec.ofNat_toNat _ _
  have outputLength : output.bytes.size = c.input.bytes.size := by rw [payload, aes128CtrXor_size]
  have counter : (readCounter (byteView c.cpu.mem) (c.cpu.regs.get .rsi)).block = c.counter := readCounter_block _ _
  have encoded : EncodedByteList (byteView s.mem) (c.cpu.regs.get .rcx) output := by
    refine ⟨by rw [← byteView_read64, cap, capBits]; exact r.capacity, by rw [← byteView_read64, position]; exact r.offset,
      by rw [← byteView_read64, outputLength, countBits]; exact r.count, ?_⟩
    intro i
    let j := i.val
    have fit : j < c.input.bytes.size := by rw [← outputLength]; exact i.isLt
    rw [position, BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.mem.read (atByte (wrapperTarget c.cpu) j) = _
    have byte := r.payload j fit
    dsimp only at byte
    rw [counter] at byte
    let expected := Crypto.Reference.aes128CtrXor (Crypto.Reference.aes128Expand c.key) c.counter c.input.bytes .full
    have within : j < expected.size := by dsimp only [expected]; rwa [aes128CtrXor_size]
    rw [byte, ← getElem!_pos expected j within]
    exact congrArg (fun b : ByteArray => b[j]!.toBitVec) payload.symm
  have ref : c.reference = (0, some output) := refEq
  refine ⟨r.link, r.stack, r.live, r.registers, by rw [ref]; exact r.status, ?_, ?_⟩
  · intro value h
    rw [ref] at h
    obtain rfl : output = value := Option.some.inj h
    exact ⟨layout, by rw [cap]; exact c.regions.grants.outputCapacity, encoded⟩
  · intro p _ off unchanged
    obtain ⟨frame, saved, target⟩ := success_footprint c room p off unchanged
    exact r.memory p frame saved target

private theorem transport_result {base : Val} (c : WrapperInvocation base) (serial : Cpu) (mem : Mem)
    (same : KeepsBorrowed c.scope serial.mem.read mem.read) (r : WrapperResult c serial) :
    WrapperResult c {serial with mem := mem} := by
  refine ⟨r.returns, r.stack, r.live, r.saved, r.status, ?_, ?_⟩
  · intro value h
    obtain ⟨layout, fit, encoded⟩ := r.output value h
    exact ⟨layout, fit, encoded.preserved layout fit c.regions.grants.entry.outputValid
      (fun p here => by
        change some ((none : Option Arm64.Perm), mem.read p) = some (none, serial.mem.read p)
        rw [same p (.inr (.inr here))])⟩
  · intro p owned stack output
    exact (same p owned).trans (r.frame p owned stack output)

private def wrapperEvents {base : Val} (c : WrapperInvocation base) : List Event :=
  if c.capacity < aes128CtrRequired c.input then wrapperRejectEvents c.cpu else wrapperSuccessEvents c.cpu

attribute [local irreducible] executeCtrReject executeCtrSuccess wrapperReady ctrXorStart wrapperSuccessEvents wrapperRejectEvents

set_option maxRecDepth 8192 in
private theorem wrapper_budget_from_call {base : Val} (c : WrapperInvocation base) (expanded call : Cpu)
    (setup : WrapperReadyEffect base c.cpu expanded call c.key)
    (counter : CtrCounterRead call) :
    40 + expandBudget + (26 + (229 + encrypt4Budget) * ctrBatches (ctrXorStart call)) = c.bound := by
  have entry := ctr_xor_entry_effect base call setup.live setup.pc counter
  have length : ctrRemaining (ctrXorStart call) = c.input.bytes.size :=
    (congrArg BitVec.toNat (entry.count.trans setup.length)).trans (count_of_input c)
  unfold WrapperInvocation.bound ctrBatches
  rw [length]

private theorem wrapper_success_budget {base : Val} (c : WrapperInvocation base)
    (room : 24 + (wrapperInputCount c.cpu).toNat ≤ (wrapperOutputCapacity c.cpu).toNat)
    (access : WrapperSuccessAccess base c.cpu c.key) :
    40 + expandBudget + wrapperXorBudget c.cpu = c.bound :=
  wrapper_budget_from_call c (wrapperExpanded c.cpu) (wrapperReady c.cpu)
    (wrapper_ready_effect base c.cpu c.key c.live c.pc room access.setup c.keyEncoding) access.helper.counter

set_option maxRecDepth 8192 in
private theorem wrapper_serial {base : Val} (c : WrapperInvocation base) :
    ∃ serial, CtrNativeRun base c.authority c.cpu (wrapperEvents c) serial ∧
      (wrapperEvents c).length ≤ c.bound ∧ WrapperResult c serial := by
  by_cases short : c.capacity < aes128CtrRequired c.input
  · have short' : (wrapperOutputCapacity c.cpu).toNat < 24 + (wrapperInputCount c.cpu).toNat := by
      rw [count_of_input c]
      exact short
    have checked := wrapper_reject_replay_of_regions base c.cpu c.authority c.regions.grants.entry c.live c.pc
      (c.image _ (by decide)) c.link short' c.code c.codeRights
    generalize executeCtrReject c.cpu = serial at checked
    obtain ⟨run, size, r⟩ := checked
    rw [wrapperEvents, if_pos short]
    refine ⟨serial, run, ?_, reject_result c serial short r⟩
    unfold WrapperInvocation.bound
    rw [size]
    split <;> omega
  · have room : aes128CtrRequired c.input ≤ c.capacity := Nat.le_of_not_lt short
    have room' : 24 + (wrapperInputCount c.cpu).toNat ≤ (wrapperOutputCapacity c.cpu).toNat := by
      rw [count_of_input c]
      exact room
    have access := wrapper_success_access_of_regions base c.authority c.cpu c.regions c.key c.live c.pc room' c.keyEncoding c.image c.literals
    have checked := wrapper_success_replay_of_regions base c.cpu c.authority c.key c.input.bytes c.regions.grants
      c.live c.pc c.link room' (count_of_input c).symm c.keyEncoding (bytes_of_input c) access c.code c.codeRights
    generalize executeCtrSuccess c.cpu = serial at checked
    obtain ⟨run, size, r⟩ := checked
    rw [wrapperEvents, if_neg short]
    rw [wrapper_success_budget c room' access] at size
    exact ⟨serial, run, size, success_result c serial room r⟩

theorem wrapper_scheduled {base : Val} (c : WrapperInvocation base) (env : c.Environment) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (wrapperEvents c) out ∧
      (wrapperEvents c).length ≤ c.bound ∧ WrapperResult c out ∧
      ∀ e ∈ wrapperEvents c, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial, native, size, r⟩ := wrapper_serial c
  obtain ⟨mem, run, same, allowed⟩ := native.scheduled_borrowed env c.permissions
    (fun _ here => .inl (.inr (.inr (.inr (.inl here)))))
  exact ⟨_, run, size, transport_result c serial mem same r, allowed⟩

set_option maxRecDepth 8192 in
private theorem wrapper_trace_public {base : Val} (a b : WrapperInvocation base)
    (same : WrapperPublic a.cpu b.cpu) : wrapperEvents a = wrapperEvents b := by
  have capacity : a.capacity = b.capacity := congrArg BitVec.toNat same.capacity
  have size : a.input.bytes.size = b.input.bytes.size :=
    (count_of_input a).symm.trans ((congrArg BitVec.toNat same.count).trans (count_of_input b))
  have required : aes128CtrRequired a.input = aes128CtrRequired b.input := congrArg (24 + ·) size
  by_cases short : a.capacity < aes128CtrRequired a.input
  · have other : b.capacity < aes128CtrRequired b.input := by rwa [← capacity, ← required]
    rw [wrapperEvents, wrapperEvents, if_pos short, if_pos other]
    apply wrapper_rejection_public_trace base same a.pc a.live b.live
    · exact wrapper_header_read_of_regions a.regions.grants.entry
    · exact wrapper_header_read_of_regions b.regions.grants.entry
    · exact a.image _ (by decide)
    · rw [count_of_input a]; exact short
  · have other : ¬ b.capacity < aes128CtrRequired b.input := by rwa [← capacity, ← required]
    rw [wrapperEvents, wrapperEvents, if_neg short, if_neg other]
    have aRoom : 24 + (wrapperInputCount a.cpu).toNat ≤ (wrapperOutputCapacity a.cpu).toNat := by
      rw [count_of_input a]; exact Nat.le_of_not_lt short
    have bRoom : 24 + (wrapperInputCount b.cpu).toNat ≤ (wrapperOutputCapacity b.cpu).toNat := by
      rw [count_of_input b]; exact Nat.le_of_not_lt other
    have accessA := wrapper_success_access_of_regions base a.authority a.cpu a.regions a.key a.live a.pc aRoom a.keyEncoding a.image a.literals
    have accessB := wrapper_success_access_of_regions base b.authority b.cpu b.regions b.key b.live b.pc bRoom b.keyEncoding b.image b.literals
    exact wrapper_success_public_trace base same a.pc a.live b.live aRoom a.key b.key a.input.bytes b.input.bytes
      (count_of_input a).symm (count_of_input b).symm a.keyEncoding b.keyEncoding (bytes_of_input a) (bytes_of_input b) accessA accessB

def wrapperSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := WrapperInvocation
  Environment := WrapperInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := WrapperInvocation.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := WrapperResult
  stepBound := WrapperInvocation.bound
  scheduled := fun {base} call env events out => CtrScheduledRun base call.authority env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base call.authority profile env 0 call.cpu events out cost
  samePublic a b := WrapperPublic a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace aes128_ctr

def requirements : Stateless.Requirements := wrapperSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine wrapperSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, run, bound, result, rights⟩ := wrapper_scheduled call env
    exact ⟨out, _, run, bound, result, fun e present action picked =>
      (List.mem_singleton.mp picked).symm ▸ rights e present⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, _⟩ := wrapper_scheduled a envA
    obtain ⟨outB, runB, _, _, _⟩ := wrapper_scheduled b envB
    rw [← wrapper_trace_public a b same.1] at runB
    exact ⟨outA, outB, wrapperEvents a, profile.traceCost (wrapperEvents a), runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost path
    exact path.erase

end aes128_ctr
end Crypto.AES128CTR.X86_64
