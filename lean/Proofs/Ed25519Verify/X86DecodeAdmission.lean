import Proofs.Ed25519Verify.X86DecodeReplay

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PointDecode.X86_64
  (Caller Routine Borrowed linkedArea storage callerInput callerOutput callerLink
   LiteralContract frameBase Slot slotValue literalValue)

def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1840#64, 1840⟩

def keyRegion (s : Cpu) : Region := fieldRegion (s.regs.get .rdi)

structure FrameInput (scope : BorrowScope) (s : Cpu) (auth : Authority) : Prop where
  space : 1840 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  own : ∀ p, (frame s).Contains p → scope.exclusive p
  separate : ∀ p, scope.shared p → ¬scope.exclusive p
  read : ∀ p, (frame s).Contains p → auth.readable p
  write : ∀ p, (frame s).Contains p → auth.writable p
  canonical : ∀ p, scope.protected p → X86.canonical p = true

structure DecoderText (scope : BorrowScope) (base : Val) (s : Cpu) (auth : Authority) : Prop where
  valid : (linkedArea (decoderBase base)).Valid
  aligned : (decoderBase base).toNat % 8 = 0
  hold : ∀ p, (linkedArea (decoderBase base)).Contains p → scope.shared p
  image : ∀ r : Routine, loaded r.image (r.address (decoderBase base)) s
  execute : ∀ r : Routine, ∀ j < byteLength r.image,
    auth.executable (r.address (decoderBase base) + BitVec.ofNat 64 j)
  literals : ∀ off ∈ [Crypto.Ed25519.PointDecode.X86_64.coefficientOffset,
      Crypto.Ed25519.PointDecode.X86_64.exponentOffset, Crypto.Ed25519.PointDecode.X86_64.sqrtMinusOneOffset], ∀ p,
    (fieldRegion (decoderBase base + BitVec.ofNat 64 off)).Contains p → auth.readable p

structure KeyInput (scope : BorrowScope) (s : Cpu) (auth : Authority) : Prop where
  valid : (keyRegion s).Valid
  aligned : (keyRegion s).base.toNat % 8 = 0
  hold : ∀ p, (keyRegion s).Contains p → scope.shared p
  read : ∀ p, (keyRegion s).Contains p → auth.readable p

structure DecoderDispatch (base : Val) (root child : Cpu) : Prop where
  live : child.ms = none
  pc : child.rip = decoderBase base
  stack : child.regs.get .rsp = root.regs.get .rsp - 672#64
  key : child.regs.get .rdi = root.regs.get .rdi
  output : child.regs.get .rsi = root.regs.get .rsp - 664#64
  link : child.mem.readSize .q (child.regs.get .rsp) = base + 41#64
  linkCanonical : X86.canonical (base + 41#64) = true

theorem decoder_dispatch_from_entry (base : Val) (root : Cpu)
    (pc : root.rip = base) (live : root.ms = none)
    (target : canonical (decoderBase base) = true) (link : canonical (base + 41#64) = true) :
    DecoderDispatch base root (decodeEntry (entered root)) := by
  obtain ⟨alive, atEntry, stack, memory⟩ := entered_shape root
  have placed := decoder_enter base (entered root) (alive.trans live) (atEntry.trans (by rw [pc])) target
  have setup := decoder_setup (entered root) (alive.trans live)
  have beforeStack : (entered root).regs.get .rsp = root.regs.get .rsp - 664#64 := by
    rw [stack, Regs.get_set_same]
  have entryStack : (decodeEntry (entered root)).regs.get .rsp = (entered root).regs.get .rsp - 8#64 := by
    rw [placed, Regs.get_set_same]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, link⟩
  · rw [placed, setup]
    exact alive.trans live
  · rw [placed]
  · rw [entryStack, beforeStack, BitVec.sub_sub]
    rfl
  · simp (config := {decide := true}) only [placed, setup, stack, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) only [placed, setup, Regs.get_set_same, Regs.get_set_ne, beforeStack]
  · rw [entryStack, placed]
    exact Crypto.X86_64.read64_write64 _ _ _

theorem DecoderDispatch.regions {base root child} (call : DecoderDispatch base root child) :
    storage child = regionSlice (frame root) 520 648 ∧
    callerLink child = regionSlice (frame root) 1168 8 ∧
    callerOutput child = regionSlice (frame root) 1176 128 ∧
    callerInput child = keyRegion root := by
  have slice (off len : Nat) (le : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨root.regs.get .rsp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [storage, call.stack, slice _ _ (by decide), BitVec.sub_sub]
    rfl
  · rw [callerLink, call.stack, slice _ _ (by decide)]
  · rw [callerOutput, call.output, slice _ _ (by decide)]
  · rw [callerInput, call.key, keyRegion]

set_option maxHeartbeats 2300000 in
def admitDecoder {base root child scope auth}
    (call : DecoderDispatch base root child) (frameIn : FrameInput scope root auth)
    (text : DecoderText scope base child auth) (key : KeyInput scope root auth) :
    Caller (decoderBase base) := by
  have workEq := call.regions.1
  have linkEq := call.regions.2.1
  have outEq := call.regions.2.2.1
  have keyEq := call.regions.2.2.2
  have frameValid : (frame root).Valid := stackRegion_valid _ _ frameIn.space
  have workFit : 520 + 648 ≤ 1840 := by decide
  have linkFit : 1168 + 8 ≤ 1840 := by decide
  have outFit : 1176 + 128 ≤ 1840 := by decide
  have workIn : ∀ p, (storage child).Contains p → (frame root).Contains p :=
    fun p h => regionSlice_inside _ _ _ frameValid workFit p (workEq ▸ h)
  have linkIn : ∀ p, (callerLink child).Contains p → (frame root).Contains p :=
    fun p h => regionSlice_inside _ _ _ frameValid linkFit p (linkEq ▸ h)
  have outIn : ∀ p, (callerOutput child).Contains p → (frame root).Contains p :=
    fun p h => regionSlice_inside _ _ _ frameValid outFit p (outEq ▸ h)
  have workSeparate : ∀ p, (storage child).Contains p → ¬(Borrowed (decoderBase base) child).shared p := by
    intro p h shared
    have x := frameIn.own _ (workIn _ h)
    rcases shared with code | input | link
    · exact frameIn.separate _ (text.hold _ code) x
    · exact frameIn.separate _ (key.hold _ (keyEq ▸ input)) x
    · exact regionSlices_disjoint (frame root) 520 648 1168 8 frameValid (by decide) linkFit p ⟨workEq ▸ h, linkEq ▸ link⟩
  have outputSeparate : ∀ p, (callerOutput child).Contains p → ¬(Borrowed (decoderBase base) child).shared p := by
    intro p h shared
    have x := frameIn.own _ (outIn _ h)
    rcases shared with code | input | link
    · exact frameIn.separate _ (text.hold _ code) x
    · exact frameIn.separate _ (key.hold _ (keyEq ▸ input)) x
    · exact regionSlices_disjoint (frame root) 1168 8 1176 128 frameValid (by decide) outFit p ⟨linkEq ▸ link, outEq ▸ h⟩
  have outputWork : (storage child).Disjoint (callerOutput child) :=
    fun p h => regionSlices_disjoint (frame root) 520 648 1176 128 frameValid (by decide) outFit p ⟨workEq ▸ h.1, outEq ▸ h.2⟩
  have space : 672#64 ≤ root.regs.get .rsp := by
    change 672 ≤ (root.regs.get .rsp).toNat
    have h := frameIn.space
    omega
  have childStack : (child.regs.get .rsp).toNat = (root.regs.get .rsp).toNat - 672 := by
    rw [call.stack, BitVec.toNat_sub_of_le space]
    rfl
  have outSpace : 664#64 ≤ root.regs.get .rsp := by
    change 664 ≤ (root.regs.get .rsp).toNat
    have h := frameIn.space
    omega
  refine {
    cpu := child
    auth := auth
    live := call.live
    entry := call.pc
    image := text.image
    execute := text.execute
    linkedValid := text.valid
    stackFits := by rw [childStack]; have h := frameIn.space; omega
    stackAligned := by rw [childStack]; have h := frameIn.aligned; have k := frameIn.space; omega
    inputValid := keyEq ▸ key.valid
    inputAligned := keyEq ▸ key.aligned
    outputValid := outEq ▸ regionSlice_valid _ _ _ frameValid outFit
    outputAligned := by
      rw [callerOutput, call.output, BitVec.toNat_sub_of_le outSpace]
      change ((root.regs.get .rsp).toNat - 664) % 8 = 0
      have h := frameIn.aligned
      have k := frameIn.space
      omega
    linkValid := linkEq ▸ regionSlice_valid _ _ _ frameValid linkFit
    linkCanonical := call.link ▸ call.linkCanonical
    address := ?_
    stackSeparate := workSeparate
    outputSeparate := outputSeparate
    stackOutput := outputWork
    inputRead := fun p h => key.read p (keyEq ▸ h)
    returnRead := fun p h => frameIn.read p (linkIn p h)
    literalRead := text.literals
    stackRead := fun p h => frameIn.read p (workIn p h)
    stackWrite := fun p h => frameIn.write p (workIn p h)
    outputWrite := fun p h => frameIn.write p (outIn p h)
    baseAligned := text.aligned
  }
  intro p h
  apply frameIn.canonical
  rcases h with (code | input | link) | (work | out)
  · exact .inl (text.hold p code)
  · exact .inl (key.hold p (keyEq ▸ input))
  · exact .inr (frameIn.own p (linkIn p link))
  · exact .inr (frameIn.own p (workIn p work))
  · exact .inr (frameIn.own p (outIn p out))

end Crypto.Ed25519.Verify.X86_64
