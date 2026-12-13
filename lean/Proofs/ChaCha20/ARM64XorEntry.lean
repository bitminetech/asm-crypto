import Proofs.ChaCha20.ARM64BlockEqual
import Proofs.ChaCha20.ARM64XorWrapperTrace

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions writeWords_canRead writeWords_canWrite)

def xorKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def xorNonceRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 12⟩
def xorInputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x3, (s.readReg64 .x5).toNat⟩
def xorOutputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x4, (s.readReg64 .x5).toNat⟩
def xorFrameRegion (s : Arm64.State) : Region := ⟨s.sp - 208#64, 208⟩

def linkedRegion (base : Address) : Region := ⟨base, xorOffset + xorSize⟩

def xorScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (xorKeyRegion s).Contains p ∨ (xorNonceRegion s).Contains p ∨
    (xorInputRegion s).Contains p ∨ (linkedRegion base).Contains p
  exclusive p := (xorFrameRegion s).Contains p ∨ (xorOutputRegion s).Contains p

structure XorInvocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = atByte base xorBodyOffset
  code : (program base).CodeLoaded cpu.mem
  running : cpu.status = .Running
  stackAligned : cpu.sp.toNat % 16 = 0
  stackAvailable : 208 ≤ cpu.sp.toNat
  keyAligned : (xorKeyRegion cpu).base.toNat % 8 = 0
  nonceAligned : (xorNonceRegion cpu).base.toNat % 8 = 0
  sourceAligned : (xorInputRegion cpu).base.toNat % 8 = 0
  targetAligned : (xorOutputRegion cpu).base.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  counterBound : (UInt32.ofBitVec (cpu.readReg32 .x2)).toNat +
    ((xorInputRegion cpu).bytes + 63) / 64 ≤ 2 ^ 32
  keyExtent : (xorKeyRegion cpu).Valid
  nonceExtent : (xorNonceRegion cpu).Valid
  inputExtent : (xorInputRegion cpu).Valid
  outputExtent : (xorOutputRegion cpu).Valid
  imageExtent : (linkedRegion base).Valid
  keyFrame : (xorKeyRegion cpu).Disjoint (xorFrameRegion cpu)
  nonceFrame : (xorNonceRegion cpu).Disjoint (xorFrameRegion cpu)
  inputFrame : (xorInputRegion cpu).Disjoint (xorFrameRegion cpu)
  outputKey : (xorOutputRegion cpu).Disjoint (xorKeyRegion cpu)
  outputNonce : (xorOutputRegion cpu).Disjoint (xorNonceRegion cpu)
  outputInput : (xorOutputRegion cpu).Disjoint (xorInputRegion cpu)
  outputFrame : (xorOutputRegion cpu).Disjoint (xorFrameRegion cpu)
  imageFrame : (linkedRegion base).Disjoint (xorFrameRegion cpu)
  imageOutput : (linkedRegion base).Disjoint (xorOutputRegion cpu)
  keyRead : ∀ p, (xorKeyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  nonceRead : ∀ p, (xorNonceRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  inputRead : ∀ p, (xorInputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  frameRead : ∀ p, (xorFrameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  frameWrite : ∀ p, (xorFrameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (xorOutputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (xorScope base cpu) cpu.mem

theorem XorInvocation.frameExtent {base : Address} (call : XorInvocation base) :
    (xorFrameRegion call.cpu).Valid := by
  have bounded := call.cpu.sp.isLt
  have available := call.stackAvailable
  change (call.cpu.sp - 208#64).toNat + 208 ≤ 2 ^ 64
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 208 + call.cpu.sp.toNat) % 2 ^ 64 + 208 ≤ 2 ^ 64
  rw [show 2 ^ 64 - 208 + call.cpu.sp.toNat = call.cpu.sp.toNat - 208 + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Resources needed by the decoded XOR call, independent of the enclosing borrow scope. -/
structure XorResources (cpu : Arm64.State) : Prop where
  running : cpu.status = .Running
  stackAligned : cpu.sp.toNat % 16 = 0
  frameExtent : (xorFrameRegion cpu).Valid
  counterBound : (UInt32.ofBitVec (cpu.readReg32 .x2)).toNat +
    ((xorInputRegion cpu).bytes + 63) / 64 ≤ 2 ^ 32
  keyExtent : (xorKeyRegion cpu).Valid
  nonceExtent : (xorNonceRegion cpu).Valid
  inputExtent : (xorInputRegion cpu).Valid
  outputExtent : (xorOutputRegion cpu).Valid
  keyFrame : (xorKeyRegion cpu).Disjoint (xorFrameRegion cpu)
  nonceFrame : (xorNonceRegion cpu).Disjoint (xorFrameRegion cpu)
  inputFrame : (xorInputRegion cpu).Disjoint (xorFrameRegion cpu)
  outputKey : (xorOutputRegion cpu).Disjoint (xorKeyRegion cpu)
  outputNonce : (xorOutputRegion cpu).Disjoint (xorNonceRegion cpu)
  outputInput : (xorOutputRegion cpu).Disjoint (xorInputRegion cpu)
  outputFrame : (xorOutputRegion cpu).Disjoint (xorFrameRegion cpu)
  keyRead : ∀ p, (xorKeyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  nonceRead : ∀ p, (xorNonceRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  inputRead : ∀ p, (xorInputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  frameRead : ∀ p, (xorFrameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  frameWrite : ∀ p, (xorFrameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (xorOutputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true

theorem XorInvocation.resources {base : Address} (call : XorInvocation base) : XorResources call.cpu :=
  ⟨call.running, call.stackAligned, call.frameExtent, call.counterBound, call.keyExtent, call.nonceExtent,
    call.inputExtent, call.outputExtent, call.keyFrame, call.nonceFrame, call.inputFrame, call.outputKey,
    call.outputNonce, call.outputInput, call.outputFrame, call.keyRead, call.nonceRead, call.inputRead,
    call.frameRead, call.frameWrite, call.outputWrite⟩

private theorem apart (x y : Region) (xValid : x.Valid) (yValid : y.Valid) (sep : x.Disjoint y)
    (i : Nat) (bound : i < x.bytes) : y.bytes ≤ (atByte x.base i - y.base).toNat :=
  caller_outside_delta y yValid _ fun h =>
    sep _ ⟨caller_region_contains_offset x xValid i bound, h⟩

private theorem stack_slice (s : Arm64.State) (offset span : Nat) (fits : offset + span ≤ 208)
    (positive : 0 < span) (valid : (xorFrameRegion s).Valid) :
    let slice : Region := ⟨atByte (xorFrameRegion s).base offset, span⟩
    slice.Valid ∧ ∀ p, slice.Contains p → (xorFrameRegion s).Contains p := by
  have field : (xorFrameRegion s).base.toNat + 208 ≤ 2 ^ 64 := valid
  let p := (xorFrameRegion s).base.toNat
  change (p + 208 ≤ 2 ^ 64) at field
  have addr : (atByte (xorFrameRegion s).base offset).toNat = p + offset := by
    have small : offset < 2 ^ 64 := by omega
    have sum : p + offset < 2 ^ 64 := by omega
    change ((xorFrameRegion s).base + BitVec.ofNat 64 offset).toNat = p + offset
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact Nat.mod_eq_of_lt sum
  dsimp only [Region.Valid, Region.Contains]
  rw [addr]
  refine ⟨by omega, ?_⟩
  intro a ha
  change p ≤ a.toNat ∧ a.toNat < p + 208
  omega

private theorem aligned_sub {p : Address} (aligned : p.toNat % 16 = 0) (n : Nat)
    (small : n < 2 ^ 64) (multiple : n % 16 = 0) : (p - BitVec.ofNat 64 n) &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  rw [show (15#64).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  change ((2 ^ 64 - n + p.toNat) % 2 ^ 64) % 16 = 0
  omega

private theorem setup_counter (s : Arm64.State) :
    streamCounter (streamSetup s) = UInt32.ofBitVec (s.readReg32 .x2) := by
  simp (config := { decide := true }) [streamCounter, streamSetup, installXorArgs,
    Crypto.HMACSHA256.ARM64.enteredState, Arm64.State.readReg32, Arm64.State.writeReg32,
    BitVec.truncate_eq_setWidth, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x29]

theorem XorResources.inputs_away {cpu : Arm64.State} (call : XorResources cpu) :
    inputDisjoint cpu (cpu.readReg64 .x0) 32 ∧
    inputDisjoint cpu (cpu.readReg64 .x1) 12 ∧
    inputDisjoint cpu (cpu.readReg64 .x3) (cpu.readReg64 .x5).toNat := by
  have frame := stack_slice cpu 112 96 (by decide) (by decide) call.frameExtent
  have beginFrame : atByte (xorFrameRegion cpu).base 112 = wrapperFrame cpu := by
    simp [xorFrameRegion, wrapperFrame, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [beginFrame] at frame
  exact ⟨fun i hi => apart (xorKeyRegion cpu) _ call.keyExtent frame.1
      (fun p h => call.keyFrame p ⟨h.1, frame.2 p h.2⟩) i hi,
    fun i hi => apart (xorNonceRegion cpu) _ call.nonceExtent frame.1
      (fun p h => call.nonceFrame p ⟨h.1, frame.2 p h.2⟩) i hi,
    fun i hi => apart (xorInputRegion cpu) _ call.inputExtent frame.1
      (fun p h => call.inputFrame p ⟨h.1, frame.2 p h.2⟩) i hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem XorResources.entry {cpu : Arm64.State} (call : XorResources cpu) : XorEntry cpu := by
  let s := cpu
  let u := streamSetup s
  obtain ⟨_, stack, key, nonce, source, target, count⟩ := setup_values s
  change u.sp = s.sp - 176#64 at stack
  have size : remainingBytes u = (xorInputRegion s).bytes := congrArg BitVec.toNat count
  have f : frameBase u = (xorFrameRegion s).base := by
    simp [frameBase, xorFrameRegion, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have scratch : u.sp = atByte (xorFrameRegion s).base 32 := by
    simp [stack, xorFrameRegion, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have saves : wrapperFrame s = atByte (xorFrameRegion s).base 112 := by
    simp [wrapperFrame, xorFrameRegion, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have st : s.spAligned = true := by
    unfold Arm64.State.spAligned
    have h := aligned_sub call.stackAligned 0 (by decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, beq_iff_eq] using h
  have saveAlign : wrapperFrame s &&& 15#64 = 0#64 :=
    aligned_sub call.stackAligned 96 (by decide) (by decide)
  have aligned : u.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [stack, beq_iff_eq]
    exact aligned_sub call.stackAligned 176 (by decide) (by decide)
  have read (p : Address) (n : Nat) (h : s.mem.canRead p n = true) : u.mem.canRead p n = true :=
    writeWords_canRead _ _ _ _ p n h
  have write (p : Address) (n : Nat) : u.mem.canWrite p n = s.mem.canWrite p n :=
    writeWords_canWrite _ _ _ _ p n
  have frameRead (i n : Nat) (h : i + n ≤ 208) :
      u.mem.canRead (atByte (xorFrameRegion s).base i) n = true :=
    read _ _ (caller_region_read _ _ call.frameExtent call.frameRead i n h)
  have frameWrite (i n : Nat) (h : i + n ≤ 208) :
      s.mem.canWrite (atByte (xorFrameRegion s).base i) n = true :=
    caller_region_write _ _ call.frameExtent call.frameWrite i n h
  have block := stack_slice s 0 32 (by decide) (by decide) call.frameExtent
  have tmp := stack_slice s 32 68 (by decide) (by decide) call.frameExtent
  have saved := stack_slice s 112 96 (by decide) (by decide) call.frameExtent
  simp only [atByte, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at block
  rw [← scratch] at tmp
  rw [← saves] at saved
  let a : Region := ⟨frameBase u, 32⟩
  let b : Region := ⟨u.sp, 68⟩
  have subA : a.Valid ∧ ∀ p, a.Contains p → (xorFrameRegion s).Contains p := by
    dsimp only [a]
    rw [f]
    exact block
  have subB : b.Valid ∧ ∀ p, b.Contains p → (xorFrameRegion s).Contains p := tmp
  have away (r : Region) (rv : r.Valid) (sep : r.Disjoint (xorFrameRegion s)) (i : Nat) (hi : i < r.bytes) :
      32 ≤ (atByte r.base i - frameBase u).toNat ∧ 68 ≤ (atByte r.base i - u.sp).toNat :=
    ⟨apart r a rv subA.1 (fun p h => sep p ⟨h.1, subA.2 p h.2⟩) i hi,
      apart r b rv subB.1 (fun p h => sep p ⟨h.1, subB.2 p h.2⟩) i hi⟩
  have outApart (r : Region) (rv : r.Valid) (apart : (xorOutputRegion s).Disjoint r)
      (i : Nat) (hi : i < r.bytes) (j : Nat) (hj : j < (xorOutputRegion s).bytes) :
      atByte r.base i ≠ atByte (xorOutputRegion s).base j := by
    intro eq
    apply apart (atByte r.base i)
    exact ⟨eq ▸ caller_region_contains_offset _ call.outputExtent j hj, caller_region_contains_offset _ rv i hi⟩
  refine ⟨st, saveAlign, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [saves]
    change s.mem.canWrite (atByte (atByte (xorFrameRegion s).base 112) (8 * i.val)) 8 = true
    rw [atByte_add]
    have bound := i.isLt
    exact frameWrite (112 + 8 * i.val) 8 (by omega)
  · intro i
    rw [saves]
    change u.mem.canRead (atByte (atByte (xorFrameRegion s).base 112) (8 * i.val)) 8 = true
    rw [atByte_add]
    have bound := i.isLt
    exact frameRead _ _ (by omega)
  · refine ⟨⟨call.running, aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [f]
      exact frameRead _ _ (by omega)
    · intro i hi
      rw [f, write]
      exact frameWrite _ _ (by omega)
    · intro i hi
      rw [key]
      exact read _ _ (caller_region_read _ _ call.keyExtent call.keyRead (4 * i) 4 (by change _ ≤ 32; omega))
    · intro i hi
      rw [nonce]
      exact read _ _ (caller_region_read _ _ call.nonceExtent call.nonceRead (4 * i) 4 (by change _ ≤ 12; omega))
    · intro i hi
      rw [key]
      exact (away _ call.keyExtent call.keyFrame i hi).1
    · intro i hi
      rw [nonce]
      exact (away _ call.nonceExtent call.nonceFrame i hi).1
    · change u.mem.canRead (atByte u.sp 64) 4 = true
      rw [scratch, atByte_add]
      exact frameRead _ _ (by decide)
    · change u.mem.canWrite (atByte u.sp 64) 4 = true
      rw [scratch, atByte_add, write]
      exact frameWrite _ _ (by decide)
    · intro i hi
      rw [key]
      exact (away _ call.keyExtent call.keyFrame i hi).2
    · intro i hi
      rw [nonce]
      exact (away _ call.nonceExtent call.nonceFrame i hi).2
    · intro i hi
      change u.mem.canWrite (atByte u.sp (4 * i)) 4 = true
      rw [scratch, atByte_add, write]
      exact frameWrite _ _ (by omega)
    · intro i n fit
      rw [source]
      exact read _ _ (caller_region_read _ _ call.inputExtent call.inputRead i n (size ▸ fit))
    · intro i n fit
      rw [target, write]
      exact caller_region_write _ _ call.outputExtent call.outputWrite i n (size ▸ fit)
    · intro i n fit
      rw [scratch, atByte_add]
      exact frameRead _ _ (by omega)
    · intro i hi j hj
      rw [source, target]
      exact outApart _ call.inputExtent call.outputInput i (size ▸ hi) j (size ▸ hj)
    · intro i hi j hj
      rw [target]
      exact outApart b subB.1 (fun p h => call.outputFrame p ⟨h.1, subB.2 p h.2⟩) i hi j (size ▸ hj)
    · intro i hi j hj
      rw [target]
      exact outApart a subA.1 (fun p h => call.outputFrame p ⟨h.1, subA.2 p h.2⟩) i hi j (size ▸ hj)
    · intro i hi
      rw [source]
      exact away _ call.inputExtent call.inputFrame i (size ▸ hi)
    · intro i hi
      rw [key]
      exact (away _ call.keyExtent call.keyFrame i hi).2
    · intro i hi
      rw [nonce]
      exact (away _ call.nonceExtent call.nonceFrame i hi).2
    · intro i hi j hj
      rw [key, target]
      exact outApart _ call.keyExtent call.outputKey i hi j (size ▸ hj)
    · intro i hi j hj
      rw [nonce, target]
      exact outApart _ call.nonceExtent call.outputNonce i hi j (size ▸ hj)
  · rw [setup_counter, size]
    exact call.counterBound
  · intro i hi
    rw [size, target]
    apply apart _ _ saved.1 call.outputExtent _ i hi
    intro p h
    exact call.outputFrame p ⟨h.2, saved.2 p h.1⟩

theorem XorInvocation.inputs_away {base : Address} (call : XorInvocation base) :
    inputDisjoint call.cpu (call.cpu.readReg64 .x0) 32 ∧
    inputDisjoint call.cpu (call.cpu.readReg64 .x1) 12 ∧
    inputDisjoint call.cpu (call.cpu.readReg64 .x3) (call.cpu.readReg64 .x5).toNat :=
  call.resources.inputs_away

theorem XorInvocation.entry {base : Address} (call : XorInvocation base) : XorEntry call.cpu :=
  call.resources.entry

end Crypto.ChaCha20.ARM64
