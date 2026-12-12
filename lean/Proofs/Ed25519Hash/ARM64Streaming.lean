import Proofs.Ed25519Hash.ARM64UpdateAdmission

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  stackRegion stackRegion_valid)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Update.ARM64 (readInput StateMatches descriptorRegion)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512.ARM64 (armRun)

structure StreamingCall (profile : LinkProfile) (base : Word) where
  cpu : State
  words : Nat
  prefixBytes : ByteArray
  message : ByteList
  extent : Nat
  pc : cpu.pc = base
  live : cpu.status = .Running
  code : (linkedProgram profile base).CodeLoaded cpu.mem
  opening : OpeningMemory cpu words
  initLink : InitLinkMemory profile base cpu
  update : UpdateLinkMemory profile base cpu
  prefixWidth : prefixBytes.size = 8 * words
  prefixValue : ∀ i : Fin prefixBytes.size,
    cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec
  frameRead : ∀ p, (openingFrame cpu).Contains p → cpu.mem.canRead p 1 = true
  messageValid : (⟨cpu.readReg64 .x2, extent⟩ : Region).Valid
  extentFits : extent < 2 ^ 64
  messageAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  messageLayout : message.WellFormed
  messageSize : message.size ≤ extent
  messageValue : EncodedByteList cpu.mem (cpu.readReg64 .x2) message
  messageRead : ∀ p, (⟨cpu.readReg64 .x2, extent⟩ : Region).Contains p → cpu.mem.canRead p 1 = true
  messageFrame : (openingFrame cpu).Disjoint ⟨cpu.readReg64 .x2, extent⟩
  fit : prefixBytes.size + message.bytes.size < 2 ^ 64

theorem StreamingCall.prefixSize {profile base} (c : StreamingCall profile base) :
    c.prefixBytes.size = 32 ∨ c.prefixBytes.size = 64 := by
  rcases c.opening.length with n | n
  · left
    rw [c.prefixWidth, n]
  · right
    rw [c.prefixWidth, n]

theorem StreamingCall.prefixFits {profile base} (c : StreamingCall profile base) :
    initial.count.toNat + c.prefixBytes.size < 2 ^ 64 := by
  change 0 + c.prefixBytes.size < 2 ^ 64
  have := c.fit
  omega

def StreamingCall.prefixed {profile base} (c : StreamingCall profile base) :=
  (updateByteList initial (prefixDescriptor c.prefixBytes) c.prefixFits).2

set_option maxRecDepth 14000 in
theorem StreamingCall.prefixedCount {profile base} (c : StreamingCall profile base) :
    c.prefixed.count.toNat = c.prefixBytes.size :=
  prefix_update_count c.prefixBytes.data c.prefixFits

theorem StreamingCall.messageFits {profile base} (c : StreamingCall profile base) :
    c.prefixed.count.toNat + c.message.bytes.size < 2 ^ 64 := by
  rw [c.prefixedCount]
  exact c.fit

def StreamingCall.fullInput {profile base} (c : StreamingCall profile base) :=
  (updateByteList c.prefixed c.message c.messageFits).2

theorem update_congr {a b : Input} (same : a = b) (message : ByteList)
    (left : a.count.toNat + message.bytes.size < 2 ^ 64)
    (right : b.count.toNat + message.bytes.size < 2 ^ 64) :
    (updateByteList a message left).2 = (updateByteList b message right).2 := by
  subst b
  rfl

private theorem slice_miss {top p : Word} {off len : Nat}
    (valid : (stackRegion top 1088).Valid) (fit : off + len ≤ 1088)
    (outside : ¬(stackRegion top 1088).Contains p) : ¬(regionSlice (stackRegion top 1088) off len).Contains p :=
  fun hit => outside (regionSlice_inside _ _ _ valid fit _ hit)

attribute [local irreducible] armRun initEntry

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1000000 in
theorem throughBothUpdates {profile base} (c : StreamingCall profile base) :
    ∃ out events, LinkedReplay c.cpu events out ∧ out.pc = base + 96#64 ∧
      out.sp = c.cpu.sp - 336#64 ∧
      out.readReg64 .x19 = c.cpu.readReg64 .x3 ∧ out.readReg64 .x20 = c.cpu.readReg64 .x2 ∧
      out.status = .Running ∧ Unspilled c.cpu out ∧ StateMatches out.mem out.sp c.fullInput ∧
      events.length ≤ 18000 * c.message.bytes.size + 1188064 ∧
      (∀ p, ¬(openingFrame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, (savedExtent c.cpu).Contains p → out.mem.cells p = (savedMemory c.cpu).cells p) := by
  let s := c.cpu
  let top := s.sp
  let frame := openingFrame s
  let initialized := armRun (initEntry profile s c.words)
  have topSpace : 1088 ≤ top.toNat := c.opening.space
  have valid : frame.Valid := stackRegion_valid _ _ c.opening.space
  obtain ⟨front, init, count, iv, initPC, initSP, initDigest, initMessage, initLive, initRegs, initOutside, initSaved, encodedPrefix⟩ :=
    openingThroughInit profile base s c.words c.opening c.initLink c.pc c.code c.live
  have stateInitial : readInput initialized.mem initialized.sp = initial :=
    input_eq_of_components _ _ iv.chain iv.count iv.tail
  have prefixFit : (readInput initialized.mem initialized.sp).count.toNat + c.prefixBytes.size < 2 ^ 64 := by
    rw [stateInitial]
    exact c.prefixFits
  have prefixAdmission (t : State) (mem : t.mem = initialized.mem)
      (arg : t.readReg64 .x1 = HashCall.prefix.secondArgument initialized) :
      UpdateInput profile base top t (prefixDescriptor c.prefixBytes) 88 := by
    have atDescriptor : t.readReg64 .x1 = descriptorAddress s := by
      change t.readReg64 .x1 = initialized.sp + 208#64 at arg
      rw [arg, initSP]
      rfl
    have slot : descriptorRegion t 88 = regionSlice frame 960 88 := by
      change (⟨t.readReg64 .x1, 88⟩ : Region) = _
      rw [atDescriptor]
      change (⟨s.sp - 336#64 + 208#64, 88⟩ : Region) = ⟨s.sp - 1088#64 + 960#64, 88⟩
      exact congrArg (fun a => (⟨a, 88⟩ : Region)) (by bv_omega)
    refine ⟨slot.symm ▸ regionSlice_valid _ _ _ valid (by decide : 960 + 88 ≤ 1088),
      by decide, ?_, prefixDescriptor_layout _ c.prefixSize, by change 88 ≤ 88; decide, ?_, ?_, ?_, ?_⟩
    · rw [atDescriptor]
      have aligned := Crypto.Ed25519.PublicKey.ARM64.subAligned top 336 (by omega : 336 ≤ top.toNat)
        (by decide) c.opening.aligned
      have h := congrArg BitVec.toNat aligned
      rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h
      change (top - 336#64).toNat % 16 = 0 at h
      change ((top - 336#64) + 208#64).toNat % 8 = 0
      rw [BitVec.toNat_add]
      change (((top - 336#64).toNat + 208) % 2 ^ 64) % 8 = 0
      rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
      omega
    · rw [mem, atDescriptor]
      exact encodedPrefix _ c.prefixWidth c.prefixValue
    · rw [slot]
      exact regionSlices_disjoint _ 752 200 960 88 valid (by decide) (by decide : 960 + 88 ≤ 1088)
    · rw [slot]
      exact regionSlices_disjoint _ 0 752 960 88 valid (by decide) (by decide : 960 + 88 ≤ 1088)
    · intro p inside
      rw [mem]
      exact init.keepsReadable p 1 (c.frameRead p
        (regionSlice_inside _ _ _ valid (by decide : 960 + 88 ≤ 1088) p (slot ▸ inside)))
  have initSHA := c.update.advance init (fun p hit => initOutside p (fun stk => c.initLink.separate p ⟨stk, hit⟩))
  obtain ⟨prefixed, first, pre⟩ := runUpdate profile base top .prefixed initialized (prefixDescriptor c.prefixBytes) 88
    initPC (init.keepsCode c.code) initLive initSP c.opening.aligned c.opening.space c.initLink.separate
    (fun p h => init.keepsReadable p 1 (c.frameRead p h))
    (fun p h => init.keepsWritable p 1 (c.opening.frameWrite p h)) initSHA prefixAdmission prefixFit
  have preOutside (p : Word) (outside : ¬frame.Contains p) : prefixed.mem.cells p = s.mem.cells p :=
    (pre.outside p (slice_miss valid (by decide) outside) (slice_miss valid (by decide) outside)).trans
      (initOutside p outside)
  have prefixShape : StateMatches prefixed.mem initialized.sp
      (updateByteList (readInput initialized.mem initialized.sp) (prefixDescriptor c.prefixBytes) prefixFit).2 :=
    pre.value prefixFit
  have prefixInput : readInput prefixed.mem prefixed.sp = c.prefixed := by
    have result := input_eq_of_components _ _ prefixShape.chain prefixShape.count prefixShape.tail
    rw [pre.stack]
    exact result.trans (update_congr stateInitial _ _ c.prefixFits)
  have messageFit : (readInput prefixed.mem prefixed.sp).count.toNat + c.message.bytes.size < 2 ^ 64 := by
    rw [prefixInput]
    exact c.messageFits
  have firstPath := init.append pre.path
  have msgPointer := pre.messagePointer.trans initMessage
  have messageAdmission (t : State) (mem : t.mem = prefixed.mem)
      (arg : t.readReg64 .x1 = HashCall.message.secondArgument prefixed) :
      UpdateInput profile base top t c.message c.extent := by
    have ptr : t.readReg64 .x1 = s.readReg64 .x2 := arg.trans msgPointer
    have range : descriptorRegion t c.extent = ⟨s.readReg64 .x2, c.extent⟩ := by
      unfold descriptorRegion
      rw [ptr]
    refine ⟨range.symm ▸ c.messageValid, c.extentFits, ptr.symm ▸ c.messageAligned,
      c.messageLayout, c.messageSize, ?_, ?_, ?_, ?_⟩
    · rw [mem, ptr]
      exact c.messageValue.preserved c.messageLayout c.messageSize c.messageValid
        (fun p h => preOutside p (fun stk => c.messageFrame p ⟨stk, h⟩))
    · intro p h
      exact c.messageFrame p
        ⟨regionSlice_inside _ _ _ valid (by decide : 752 + 200 ≤ 1088) p h.1, range ▸ h.2⟩
    · intro p h
      exact c.messageFrame p
        ⟨regionSlice_inside _ _ _ valid (by decide : 0 + 752 ≤ 1088) p h.1, range ▸ h.2⟩
    · intro p h
      rw [mem]
      exact firstPath.keepsReadable p 1 (c.messageRead p (range ▸ h))
  have preSHA := c.update.advance firstPath (fun p hit => preOutside p (fun stk => c.initLink.separate p ⟨stk, hit⟩))
  obtain ⟨out, second, post⟩ := runUpdate profile base top .message prefixed c.message c.extent
    pre.pc (firstPath.keepsCode c.code) pre.live (pre.stack.trans initSP)
    c.opening.aligned c.opening.space c.initLink.separate
    (fun p h => firstPath.keepsReadable p 1 (c.frameRead p h))
    (fun p h => firstPath.keepsWritable p 1 (c.opening.frameWrite p h)) preSHA messageAdmission messageFit
  refine ⟨out, (front ++ first) ++ second, firstPath.append post.path, post.pc, post.stack.trans (pre.stack.trans initSP),
    post.digestPointer.trans (pre.digestPointer.trans initDigest), post.messagePointer.trans msgPointer, post.live, (initRegs.trans pre.unspilled).trans post.unspilled, ?_, ?_, ?_, ?_⟩
  · rw [post.stack]
    have value := post.value messageFit
    rw [update_congr prefixInput _ messageFit c.messageFits] at value
    exact value
  · have wordsFit : c.words ≤ 8 := by rcases c.opening.length with h | h <;> omega
    have bytesFit : c.prefixBytes.size ≤ 64 := by rw [c.prefixWidth]; omega
    have prefixCost := pre.work
    change first.length ≤ 18000 * c.prefixBytes.size + 18003 at prefixCost
    have messageCost := post.work
    simp only [List.length_append]
    omega
  · intro p outside
    exact (post.outside p (slice_miss valid (by decide) outside) (slice_miss valid (by decide) outside)).trans
      (preOutside p outside)

  · intro p saved
    have scratch : ¬(regionSlice frame 0 752).Contains p := fun hit =>
      regionSlices_disjoint _ 0 752 1056 32 valid (by decide) (by decide : 1056 + 32 ≤ 1088) p ⟨hit, saved⟩
    have ctx : ¬(regionSlice frame 752 200).Contains p := fun hit =>
      regionSlices_disjoint _ 752 200 1056 32 valid (by decide) (by decide : 1056 + 32 ≤ 1088) p ⟨hit, saved⟩
    exact (post.outside p scratch ctx).trans ((pre.outside p scratch ctx).trans (initSaved p saved))

end Crypto.Ed25519.Hash.ARM64
