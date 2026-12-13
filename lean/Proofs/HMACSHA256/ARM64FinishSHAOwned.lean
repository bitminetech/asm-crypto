import Proofs.HMACSHA256.ARM64FinishProfileSerial
import Proofs.HMACSHA256.ARM64AcceleratedKeySchedule
import Proofs.HMACSHA256.ARM64ScalarKeyBorrow

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline FinishProfile
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def profileFinishScope (fast : Bool) (os : System) (base : Addr) (s : Arm64.State) (extent : Nat) : BorrowScope where
  shared p := (finishInput s extent).Contains p ∨ (finishKey s).Contains p ∨
    (profileFinishText fast os base).Contains p ∨ (finishSHAImage fast (armSHATarget os fast base)).Contains p
  exclusive p := (profileFinishWorkspace fast s).Contains p ∨ (finishMac s).Contains p

structure FinishNestedAuthority (fast : Bool) (target : Addr) (call : Arm64.State)
    (extent : Nat) (authority : Authority) (scope : BorrowScope) : Prop where
  input : ∀ p, (callerInput call extent).Contains p → authority.readable p ∧ scope.protected p
  output : ∀ p, (callerOutput call).Contains p → authority.writable p ∧ scope.exclusive p
  stackRead : ∀ p, (⟨finishSHAStart fast call, finishSHALower fast⟩ : Region).Contains p →
    authority.readable p ∧ scope.exclusive p
  stackWrite : ∀ p, (⟨finishSHAStart fast call, finishSHALower fast⟩ : Region).Contains p → authority.writable p
  imageRead : ∀ p, (finishSHAImage fast target).Contains p → authority.readable p ∧ scope.protected p
  imageExec : ∀ p, (finishSHAImage fast target).Contains p → authority.executable p

theorem finish_scalar_sha_owned {target call input extent authority scope out hash}
    (entry : CallerEntry target call input extent)
    (serial : ShaCallResult target call out input hash)
    (grants : FinishNestedAuthority false target call extent authority scope) :
    ∀ event ∈ hash, CallAccess scope (observedAccessEvent event) := by
  have payload : callerPayload call input = regionSlice (callerInput call extent) input.offset input.bytes.size := rfl
  have payloadFits : input.offset + input.bytes.size ≤ extent := by
    rcases entry.layout with ⟨_, _, offset, count⟩
    have accessible := entry.accessible
    omega
  have code := codeLoaded_iff.mp entry.loaded
  let view : PermissionViewInputs target call input extent authority := {
    layout := entry.layout
    size64 := entry.size64
    accessible := entry.accessible
    headerFits := entry.headerFits
    length := entry.length
    messageAligned := entry.messageAligned
    digestAligned := entry.digestAligned
    stackAligned := entry.stackAligned
    stackAvailable := entry.stackAvailable
    inputValid := entry.inputValid
    outputValid := entry.outputValid
    stackValid := entry.stackValid
    imageValid := entry.imageValid
    outputInput := entry.outputInput
    outputStack := entry.outputStack
    outputImage := entry.outputImage
    stackInput := entry.stackInput
    stackImage := entry.stackImage
    inputAccessible := fun p h => (grants.input p h).1
    headerRead := fun p h => (grants.input p (view_header_subset call extent entry.headerFits p h)).1
    payloadRead := fun p h => (grants.input p
      (regionSlice_inside _ _ _ entry.inputValid payloadFits p (payload ▸ h))).1
    stackRead := fun p h => (grants.stackRead p h).1
    stackWrite := fun p h => grants.stackWrite p h
    outputWrite := fun p h => (grants.output p h).1
    imageRead := fun p h => (grants.imageRead p h).1
    imageExec := fun p h => grants.imageExec p h
    sizeValue := entry.sizeValue
    offsetValue := entry.offsetValue
    countValue := entry.countValue
    bytes := entry.bytes
    pc := entry.pc
    running := entry.running
    codeAligned := code.1
    codeBytes := fun i hi => (code.2.2 i hi).1 }
  obtain ⟨logicalOut, logicalObs, logical⟩ := sha256_logical_safe target call input extent authority view
  have sameInputs : SamePublicCall call (logicalState target call input) :=
    ⟨rfl, rfl, rfl, rfl, (logicalMemory_read64 target call input _).symm⟩
  have observations := (sha256_observations_equal target call (logicalState target call input) input.bytes input.bytes
    (caller_entry_inputs _ _ _ _ entry) (permission_view_inputs _ _ _ _ _ view) sameInputs rfl
    out logicalOut hash logicalObs serial.trace logical.observed).1
  have exclusive (p : Addr) (h : (shaBorrowScope target call extent).exclusive p) : scope.exclusive p :=
    h.elim (fun digest => (grants.output p digest).2) (fun stack => (grants.stackRead p stack).2)
  intro e member
  have own := observed_call_access target call input extent authority view logicalOut logicalObs logical e
    (observations ▸ member)
  refine ⟨?_, fun p h => exclusive p (own.2.1 p h), own.2.2⟩
  intro p h
  rcases own.1 p h with (incoming | code) | writable
  · exact (grants.input p incoming).2
  · exact (grants.imageRead p code).2
  · exact .inr (exclusive p writable)

theorem finish_accelerated_sha_owned {target call input extent authority scope out hash}
    (entry : Crypto.ARM64.SHA.CallerEntry target call input extent authority)
    (serial : Crypto.ARM64.SHA.ObservedSteps target call out hash true)
    (grants : FinishNestedAuthority true target call extent authority scope) :
    ∀ event ∈ hash, CallAccess scope (Crypto.ARM64.SHA.Event.report event) := by
  have directional := Crypto.ARM64.SHA.native_directional_trace entry serial
  have own (p : Addr) (h : (Crypto.ARM64.SHA.callMemory target call extent).scope.exclusive p) :
      scope.exclusive p :=
    h.elim (fun digest => (grants.output p digest).2) (fun stack => (grants.stackRead p stack).2)
  intro e member
  have access := Crypto.ARM64.SHA.directional_call_access entry directional member
  refine ⟨?_, fun p h => own p (access.2.1 p h), access.2.2⟩
  intro p h
  rcases access.1 p h with (incoming | code) | exclusive
  · exact (grants.input p incoming).2
  · exact (grants.imageRead p code).2
  · exact .inr (own p exclusive)



theorem finish_nested_authority {fast os base s inner key extent authority}
    (g : ProfileFinishCaller fast os base s inner key extent authority)
    {call : Arm64.State} (stack : call.sp = s.sp - 224#64) {n : Nat}
    (read : ∀ p, (callerInput call n).Contains p →
      (finishInput s extent).Contains p ∨ (profileFinishWorkspace fast s).Contains p)
    (write : ∀ p, (callerOutput call).Contains p →
      (profileFinishWorkspace fast s).Contains p ∨ (finishMac s).Contains p) :
    FinishNestedAuthority fast (armSHATarget os fast base) call n authority (profileFinishScope fast os base s extent) := by
  let whole := profileFinishWorkspace fast s
  have valid : whole.Valid := stackRegion_valid _ _ g.available
  have nested : (⟨finishSHAStart fast call, finishSHALower fast⟩ : Region) =
      regionSlice whole 0 (finishSHALower fast) := by
    change _ = regionSlice (stackRegion s.sp (finishSHALower fast + 224)) 0 _
    rw [stackRegion_slice _ (finishSHALower fast + 224) 0 _ (by omega)]
    simp only [finishSHAStart, stack, BitVec.sub_sub, Nat.sub_zero]
    rw [BitVec.add_comm 224#64, ← show BitVec.ofNat 64 224 = 224#64 from rfl, ← BitVec.ofNat_add]
  have inside (p : Addr) (h : (⟨finishSHAStart fast call, finishSHALower fast⟩ : Region).Contains p) :
      whole.Contains p :=
    regionSlice_inside _ 0 _ valid (by change 0 + finishSHALower fast ≤ finishSHALower fast + 224; omega)
      p (nested ▸ h)
  refine ⟨?_, ?_, ?_, ?_, ?_, g.shaExecute⟩
  · intro p h
    rcases read p h with source | work
    · exact ⟨(g.inputRead p source).1, .inl (.inl source)⟩
    · exact ⟨(g.stackRead p work).1, .inr (.inl work)⟩
  · intro p h
    rcases write p h with work | mac
    · exact ⟨(g.stackWrite p work).1, .inl work⟩
    · exact ⟨(g.macWrite p mac).1, .inr mac⟩
  · exact fun p h => ⟨(g.stackRead p (inside p h)).1, .inl (inside p h)⟩
  · exact fun p h => (g.stackWrite p (inside p h)).1
  · exact fun p h => ⟨(g.shaRead p h).1, .inl (.inr (.inr (.inr h)))⟩

private theorem stack_buffer_under_finish {fast : Bool} {s : Arm64.State}
    (available : finishSHALower fast + 224 ≤ s.sp.toNat)
    (off n : Nat) (fits : off + n ≤ 224) :
    ∀ p, (⟨s.sp - 224#64 + BitVec.ofNat 64 off, n⟩ : Region).Contains p →
      (profileFinishWorkspace fast s).Contains p := by
  have valid : (profileFinishWorkspace fast s).Valid := stackRegion_valid _ _ available
  have h : (⟨s.sp - 224#64 + BitVec.ofNat 64 off, n⟩ : Region) =
      regionSlice (profileFinishWorkspace fast s) (finishSHALower fast + off) n := by
    have root := congrArg Region.base (stackRegion_slice s.sp (finishSHALower fast + 224) (finishSHALower fast) n (by omega))
    rw [show finishSHALower fast + 224 - finishSHALower fast = 224 by omega] at root
    change (profileFinishWorkspace fast s).base + BitVec.ofNat 64 (finishSHALower fast) = s.sp - 224#64 at root
    have equality : s.sp - 224#64 + BitVec.ofNat 64 off =
        (profileFinishWorkspace fast s).base + BitVec.ofNat 64 (finishSHALower fast + off) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, root]
    exact congrArg (fun b => (⟨b, n⟩ : Region)) equality
  intro p member
  exact regionSlice_inside _ _ _ valid (by change finishSHALower fast + off + n ≤ finishSHALower fast + 224; omega)
    p (h ▸ member)

private theorem finish_enter_reg (s : Arm64.State) (r : BitVec 5) (ne : r ≠ 29#5) :
    (enteredState s 224#64).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  by_cases zero : r = 31#5
  · subst r; rfl
  · simp [enteredState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem,
      Arm64.State.setPC, Arm64.RegFile.write, Arm64.RegFile.read, Arm64.Reg.x29, zero, ne]

theorem ProfileFinishBody.nested_authority {fast os base} {s out : State} {inner key extent authority}
    (g : ProfileFinishCaller fast os base s.cpu inner key extent authority)
    (body : ProfileFinishBody fast os base ⟨enteredState s.cpu 224#64, s.fpcr⟩ out inner key)
    (innerExtent : body.extent = extent) (nestedAuthority : body.authority = authority) :
    FinishNestedAuthority fast (armSHATarget os fast base)
      (profileInnerCall os fast base (enteredState s.cpu 224#64)) body.extent body.authority
        (profileFinishScope fast os base s.cpu extent) ∧
    FinishNestedAuthority fast (armSHATarget os fast base)
      (profileOuterCall os fast base body.outerList) 120 body.authority
        (profileFinishScope fast os base s.cpu extent) := by
  let start := enteredState s.cpu 224#64
  refine ⟨?_, ?_⟩
  · rw [innerExtent, nestedAuthority]
    obtain ⟨input, output, _, _, _, sp, _⟩ := inner_call_registers start
    apply finish_nested_authority g (call := profileInnerCall os fast base start) sp
    · intro p inside
      apply Or.inl
      change (⟨(profileInnerCall os fast base start).readReg64 .x0, extent⟩ : Region).Contains p at inside
      rw [show (profileInnerCall os fast base start).readReg64 .x0 = s.cpu.readReg64 .x0 from
        input.trans (finish_enter_reg s.cpu 0#5 (by decide))] at inside
      exact inside
    · intro p inside
      apply Or.inl
      change (⟨(profileInnerCall os fast base start).readReg64 .x1, 32⟩ : Region).Contains p at inside
      rw [show (profileInnerCall os fast base start).readReg64 .x1 = s.cpu.sp - 224#64 + 184#64 from output] at inside
      exact stack_buffer_under_finish g.available 184 32 (by decide) p inside
  · rw [nestedAuthority]
    obtain ⟨input, output, _, sp, _⟩ := outer_call_registers body.outerList
    apply finish_nested_authority g (call := profileOuterCall os fast base body.outerList) (sp.trans body.outerSP)
    · intro p inside
      apply Or.inr
      change (⟨(profileOuterCall os fast base body.outerList).readReg64 .x0, 120⟩ : Region).Contains p at inside
      rw [show (profileOuterCall os fast base body.outerList).readReg64 .x0 = s.cpu.sp - 224#64 + 96#64 from
        input.trans (congrArg (· + 96#64) body.outerSP)] at inside
      exact stack_buffer_under_finish g.available 96 120 (by decide) p inside
    · intro p inside
      apply Or.inr
      change (⟨(profileOuterCall os fast base body.outerList).readReg64 .x1, 32⟩ : Region).Contains p at inside
      rw [show (profileOuterCall os fast base body.outerList).readReg64 .x1 = s.cpu.readReg64 .x2 from
        output.trans (body.outerMac.trans (finish_enter_reg s.cpu 2#5 (by decide)))] at inside
      exact inside

end Crypto.HMACSHA256.ARM64
