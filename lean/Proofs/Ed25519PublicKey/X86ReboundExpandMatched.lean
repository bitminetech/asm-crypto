
import Proofs.Ed25519PublicKey.X86ReboundExpandTrace

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry seedDescriptor caller_granted)
open Crypto.Reference.SHA512Block (hashSeed)

structure ExpandAdmission (windows : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  entry : ExpandEntryMemory windows (imageBase windows base .expand) auth s
  ready : ExpandSeedSnapshot s
  sha : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows s) (seedDescriptor seed) 56 auth
  output : s.regs.get .rdi = s.regs.get .rsp + 8#64
  returnPC : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  read : ∀ j < 32, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  write : ∀ j < 32, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rdi + BitVec.ofNat 64 j)
  frame : ∀ j < 56, canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
    auth.readable (savedBase s + BitVec.ofNat 64 j)

private theorem expandBase (windows : Bool) (base : Val) :
    imageBase windows base .expand = base + 1040#64 := by cases windows <;> rfl

private theorem prefixOf {windows base auth s seed} (a : ExpandAdmission windows base auth s seed) :
    ExpandPrefixPlacement windows (base + 1040#64) auth s :=
  expandBase windows base ▸ expandPrefix_fromMemory a.entry

private theorem linkedAfterSHA {windows base auth s seed out} (a : ExpandAdmission windows base auth s seed)
    (p : ExpandPrefixPlacement windows (imageBase windows base .expand) auth s)
    (sha : FramedSeed (expandSHAEntry windows s) seed a.sha out) :
    loaded (expandImage windows) (imageBase windows base .expand) out := by
  obtain ⟨_, run⟩ := expandPrefix_linkedPath p
  have text := run.keepsText a.entry.text a.entry.code
  intro j inside
  let addr := imageBase windows base .expand + BitVec.ofNat 64 j
  have aside : ¬ (Crypto.SHA512Blocks.X86_64.Caller.callScope
      (imageBase windows base .sha512) (expandSHAEntry windows s) 56).exclusive addr :=
     fun write => a.entry.code.separate addr (a.entry.code.code j inside).2 ((caller_granted a.sha).2.1 _ write)
  exact (congrArg UInt8.ofBitVec (sha.frame addr aside)).trans (text j inside)

private theorem expandedKeepsCallerByte {windows base auth s out seed}
    (a : ExpandAdmission windows base auth s seed)
    (sha : FramedSeed (expandSHAEntry windows s) seed a.sha out)
    (suffix : ExpandSuffixResult windows base auth out seed s (s.mem.readSize .q (s.regs.get .rsp)))
    (output : out.regs.get .rbx = s.regs.get .rdi)
    (j : Fin 304) (disjoint : 48 ≤ j.val)
    (outsideSHA : ¬(Crypto.SHA512Blocks.X86_64.Caller.callScope
      (imageBase windows base .sha512) (expandSHAEntry windows s) 56).exclusive
      (savedBase s + BitVec.ofNat 64 j.val))
    (outsideDigest : 32 ≤ (savedBase s + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat) :
    (run expandRestore (run expandClamp out)).mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      s.mem.read (savedBase s + BitVec.ofNat 64 j.val) := by
  let p := savedBase s + BitVec.ofNat 64 j.val
  change 32 ≤ (p - s.regs.get .rdi).toNat at outsideDigest
  have head := expandHashEntry_keepsCallerCells (expandPrefix_fromMemory a.entry) a.ready.toExpandDescriptorRead j
  have low : p ≠ clampOutput out := by
    intro same
    have : (p - s.regs.get .rdi).toNat = 0 := by rw [same, show clampOutput out = _ from output, BitVec.sub_self]; rfl
    omega
  have high : p ≠ clampOutput out + 31#64 := by
    intro same
    have : (p - s.regs.get .rdi).toNat = 31 := by
      rw [same, show clampOutput out = _ from output, BitVec.add_comm, BitVec.add_sub_cancel]; rfl
    omega
  have outsidePushed : 48 ≤ (p - savedBase s).toNat := by
    change 48 ≤ (savedBase s + BitVec.ofNat 64 j.val - savedBase s).toNat
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    exact disjoint
  have kept : (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p = s.mem.read p := by
    rw [← frame_saved_memory .entry s]
    exact frame_saved_outside _ _ _ outsidePushed
  exact (congrArg (fun m : Mem => m.read p) suffix.memory).trans
    ((clamp_keeps_byte sha.native.abi.live p low high).trans ((sha.frame p outsideSHA).trans (head.trans kept)))

structure Expanded {windows : Bool} {base : Val} {auth : Authority} {s : Cpu}
    {seed : Vector UInt8 32} (admission : ExpandAdmission windows base auth s seed) (out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  scalar : ∀ i : Fin 32, out.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
    (prunedBytes (hashSeed seed))[i.val].toBitVec
  frame : ∀ j : Fin 304, 48 ≤ j.val →
    ¬(Crypto.SHA512Blocks.X86_64.Caller.callScope
      (imageBase windows base .sha512) (expandSHAEntry windows s) 56).exclusive (savedBase s + BitVec.ofNat 64 j.val) →
    32 ≤ (savedBase s + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat →
    out.mem.read (savedBase s + BitVec.ofNat 64 j.val) = s.mem.read (savedBase s + BitVec.ofNat 64 j.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem reboundExpand_matched {windows base auth s t seedS seedT}
    (a : ExpandAdmission windows base auth s seedS) (b : ExpandAdmission windows base auth t seedT)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (src : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events outS outT, Replay windows base auth s events outS ∧ Replay windows base auth t events outT ∧
      Expanded a outS ∧ Expanded b outT ∧ events.length ≤ 25256 := by
  let ps := expandPrefix_fromMemory a.entry
  let pt := expandPrefix_fromMemory b.entry
  have pc := a.entry.pc.trans b.entry.pc.symm
  obtain ⟨first, preS, preT, plen⟩ := reboundBeforeSHA_matched ps pt pc sp src a.entry.live b.entry.live
  have dst := a.output.trans ((congrArg (· + 8#64) sp).trans b.output.symm)
  have hS := expandHashEntry_data ps a.ready
  have hT := expandHashEntry_data pt b.ready
  have callStack := hS.stack.trans ((congrArg (· - 128#64) sp).trans hT.stack.symm)
  have callSource := hS.descriptor.trans ((congrArg (· - 120#64) sp).trans hT.descriptor.symm)
  have callOutput := hS.output.trans (dst.trans hT.output.symm)
  obtain ⟨middle, shaS, shaT, hashS, hashT, resultS, resultT, hlen⟩ :=
    matchedFramedSHA a.sha b.sha callStack callSource callOutput
  have textS := linkedAfterSHA a ps resultS
  have textT := linkedAfterSHA b pt resultT
  have suffixS := (reboundExpandTail (prefixOf a) a.ready a.sha resultS a.output textS a.entry.code
    a.returnPC a.read a.write a.frame).1
  have suffixT := (reboundExpandTail (prefixOf b) b.ready b.sha resultT b.output textT b.entry.code
    b.returnPC b.read b.write b.frame).1
  have outputReg (u : Cpu) (state : ExpandSeedSnapshot u)
      (place : ExpandPrefixPlacement windows (imageBase windows base .expand) auth u)
      {seed : Vector UInt8 32} {out : Cpu}
      (admitted : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows u) (seedDescriptor seed) 56 auth)
      (h : FramedSeed (expandSHAEntry windows u) seed admitted out) : out.regs.get .rbx = u.regs.get .rdi := by
    have view := call_operands (expandCallSite u) (hashOffset windows - 89#64) place.call.live place.call.canonical
    exact (h.native.abi.saved ⟨0, by decide⟩).trans (view.2.2.2.1.trans (expandPrefix_destinationHeld u state.live))
  have heldS := outputReg s a.ready ps a.sha resultS
  have heldT := outputReg t b.ready pt b.sha resultT
  have afterPC := (shaReturnLink (prefixOf a) a.sha resultS).trans (shaReturnLink (prefixOf b) b.sha resultT).symm
  have afterSP := resultS.native.abi.stack.trans
    ((congrArg (· + 8#64) callStack).trans resultT.native.abi.stack.symm)
  obtain ⟨suffix, postS, postT, slen⟩ := reboundAfterSHA_matched suffixS suffixT afterPC
    (heldS.trans (dst.trans heldT.symm)) afterSP
  refine ⟨_, _, _, (preS.append hashS).append postS, (preT.append hashT).append postT, ?_, ?_, ?_⟩
  · exact ⟨suffixS.stack, suffixS.ret, suffixS.live, suffixS.registers,
      fun i => (congrArg (fun p : Val => (run expandRestore (run expandClamp shaS)).mem.read
        (p + BitVec.ofNat 64 i.val)) heldS.symm).trans (suffixS.scalar i), expandedKeepsCallerByte a resultS suffixS heldS⟩
  · exact ⟨suffixT.stack, suffixT.ret, suffixT.live, suffixT.registers,
      fun i => (congrArg (fun p : Val => (run expandRestore (run expandClamp shaT)).mem.read
        (p + BitVec.ofNat 64 i.val)) heldT.symm).trans (suffixT.scalar i), expandedKeepsCallerByte b resultT suffixT heldT⟩
  · simp only [List.length_append]
    omega

end Crypto.Ed25519.PublicKey.X86_64.Rebound
