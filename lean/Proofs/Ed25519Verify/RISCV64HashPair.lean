import Proofs.Ed25519Verify.RISCV64RootMemory
import Proofs.Ed25519Verify.RISCV64ReadResources
import Proofs.Ed25519Sign.RISCV64Digest

namespace Crypto.Ed25519.Verify.RISCV64.Hash

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.Hash.RISCV64 (NativeCall WrapperText UpdateText shaBase shaRegion ivBase initBase finalBase
  fullFrame prefixRegion lengthRegion digestRegion messageRegion wrapperRegion)
open Crypto.Reference (ByteList)
open Crypto.Keccak256 (byteLength)

structure ABI (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = base + 0x280#64
  sp : s.reg 2#5 = root.reg 2#5 - 720#64
  prefixPtr : s.reg 10#5 = s.reg 2#5 + 480#64
  lengthPtr : s.reg 11#5 = base + 0x1838#64
  messagePtr : s.reg 12#5 = root.reg 11#5
  outputPtr : s.reg 13#5 = s.reg 2#5 + 384#64
  link : s.reg 1#5 = base + 222#64

structure Text (base : Addr) (s : CPU) where
  wrapper : WrapperText (base + 0x280#64) s
  init : CallerText Crypto.SHA512SeedImage.RISCV64.init (initBase (base + 0x280#64)) 82 s
  final : CallerText Crypto.SHA512CallerRebindImage.RISCV64.final (finalBase (base + 0x280#64))
    (byteLength Crypto.SHA512CallerRebindImage.RISCV64.final + 2) s
  update : UpdateText (base + 0x280#64) s
  sha : RAMWindow (shaBase (base + 0x280#64)) 3032
  shaRead : ∀ p, (shaRegion (base + 0x280#64)).Contains p → s.mem.canRead p 1 = true
  initial : ∀ j : Fin 64, s.mem.read8 (ivBase (base + 0x280#64) + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec

def countArea (base : Addr) : Region := ⟨base + 0x1838#64, 8⟩
def descriptorArea (root : CPU) (n : Nat) : Region := ⟨root.reg 11#5, n⟩

structure Layout (base : Addr) (root s : CPU) (scope : BorrowScope) (msg : ByteList) (n : Nat) : Prop where
  baseAligned : base.toNat % 8 = 0
  slots : RootStack root s
  count : ReadArea scope s (countArea base)
  countRead : s.mem.canRead (countArea base).base 8 = true
  countValue : s.mem.read64 (countArea base).base = 64#64
  descriptor : ReadArea scope s (descriptorArea root n)
  descriptorAligned : (root.reg 11#5).toNat % 8 = 0
  messageLayout : msg.WellFormed
  messageFits : msg.size ≤ n
  messageValue : EncodedByteList s.mem (root.reg 11#5) msg
  totalFits : 64 + msg.bytes.size < 2^64
  owned : ∀ p, (workArea root).Contains p → scope.exclusive p
  wrapper : ∀ p, (wrapperRegion (base + 0x280#64)).Contains p → scope.protected p
  sha : ∀ p, (shaRegion (base + 0x280#64)).Contains p → scope.protected p
  apartCount : (rootFrame root).Disjoint (countArea base)
  apartDescriptor : (rootFrame root).Disjoint (descriptorArea root n)
  apartWrapper : (rootFrame root).Disjoint (wrapperRegion (base + 0x280#64))
  apartSHA : (rootFrame root).Disjoint (shaRegion (base + 0x280#64))

theorem geometry {base root s} (a : ABI base root s) (n : Nat) :
    fullFrame s = regionSlice (rootFrame root) 0 1280 ∧
    prefixRegion s 8 = regionSlice (rootFrame root) 1760 64 ∧
    lengthRegion s = countArea base ∧ messageRegion s n = descriptorArea root n ∧
    digestRegion s = regionSlice (rootFrame root) 1664 64 := by
  refine ⟨(childSlice a.sp (n := 1280) (by decide)).symm, ?_, ?_, ?_, ?_⟩
  · rw [show 1760 = 1280 + 480 from rfl, slotSlice a.sp 480 64]
    simp only [prefixRegion, slot, a.prefixPtr]
  · simp only [lengthRegion, countArea, a.lengthPtr]
  · simp only [messageRegion, descriptorArea, a.messagePtr]
  · rw [show 1664 = 1280 + 384 from rfl, slotSlice a.sp 384 64]
    simp only [digestRegion, slot, a.outputPtr]

private theorem inRoot {root s off len p} (a : RootStack root s) (fit : off + len ≤ 2000)
    (h : (regionSlice (rootFrame root) off len).Contains p) : (rootFrame root).Contains p :=
  regionSlice_inside _ off len a.ram.noWrap fit p h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def admit {base root s scope msg n} (a : ABI base root s) (l : Layout base root s scope msg n)
    (text : Text base s) (pfx : ByteArray) (size : pfx.size = 64)
    (value : ∀ i : Fin pfx.size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = pfx[i.val]!.toBitVec) :
    NativeCall (base + 0x280#64) := by
  have frame := (geometry a n).1
  have pfxRegion := (geometry a n).2.1
  have count := (geometry a n).2.2.1
  have msgArea := (geometry a n).2.2.2.1
  have output := (geometry a n).2.2.2.2
  have pfxArea : ByteArea s (s.reg 10#5) 64 := by
    rw [← show (prefixRegion s 8).base = s.reg 10#5 from rfl, pfxRegion]
    exact l.slots.slice 1760 64 (by decide) (by decide) (by decide)
  have aligned : (s.reg 2#5).toNat % 16 = 0 := by
    rw [a.sp, BitVec.toNat_sub_of_le (by change 720 ≤ (root.reg 2#5).toNat; have := l.slots.enough; omega)]
    change ((root.reg 2#5).toNat - 720) % 16 = 0
    have := l.slots.aligned
    have := l.slots.enough
    omega
  have separate {r : Region} (apart : (rootFrame root).Disjoint r) :
      (fullFrame s).Disjoint r ∧ (digestRegion s).Disjoint r :=
    ⟨fun p h => apart p ⟨inRoot l.slots (by decide : 0 + 1280 ≤ 2000) (frame ▸ h.1), h.2⟩,
      fun p h => apart p ⟨inRoot l.slots (by decide : 1664 + 64 ≤ 2000) (output ▸ h.1), h.2⟩⟩
  have lenSep := separate l.apartCount
  have msgSep := separate l.apartDescriptor
  have wrapSep := separate l.apartWrapper
  have shaSep := separate l.apartSHA
  refine ⟨s, 8, pfx, msg, n, a.pc, Crypto.Poly1305.RISCV64.aligned_add _ _ l.baseAligned (by decide),
    text.wrapper, text.init, text.final, text.update, text.sha, text.shaRead, text.initial, aligned,
    by rw [frame]; exact l.slots.ram.offset (by decide) (by decide),
    fun _ h => l.slots.readable _ (inRoot l.slots (by decide : 0 + 1280 ≤ 2000) (frame ▸ h)),
    fun _ h => l.slots.writable _ (inRoot l.slots (by decide : 0 + 1280 ≤ 2000) (frame ▸ h)),
    pfxArea.ram, pfxArea.aligned, ?_, size, value, Or.inr rfl,
    a.lengthPtr.symm ▸ l.count.ram, ?_, a.lengthPtr.symm ▸ l.countRead, a.lengthPtr.symm ▸ l.countValue,
    a.messagePtr.symm ▸ l.descriptor.ram, a.messagePtr.symm ▸ l.descriptorAligned, l.messageLayout,
    l.messageFits, a.messagePtr.symm ▸ l.messageValue, fun p h => l.descriptor.read p (msgArea ▸ h),
    by change RAMWindow (digestRegion s).base 64; rw [output]; exact l.slots.ram.offset (by decide) (by decide),
    fun _ h => l.slots.writable _ (inRoot l.slots (by decide : 1664 + 64 ≤ 2000) (output ▸ h)),
    ?_, ?_, count.symm ▸ lenSep.1, msgArea.symm ▸ msgSep.1, wrapSep.1, shaSep.1,
    ?_, count.symm ▸ lenSep.2, msgArea.symm ▸ msgSep.2, wrapSep.2, shaSep.2,
    by rw [size]; exact l.totalFits, ?_⟩
  · intro j hj
    exact ((Bool.and_eq_true _ _).mp (pfxArea.readWord (8 * j) (by omega) (by omega)).1).2
  · rw [a.lengthPtr]
    exact Crypto.Poly1305.RISCV64.aligned_add _ _ l.baseAligned (by decide)
  · rw [output, frame]
    exact fun p h => regionSlices_disjoint _ 0 1280 1664 64 l.slots.ram.noWrap (by decide) (by change _ ≤ 2000; decide) p ⟨h.2, h.1⟩
  · rw [frame, pfxRegion]
    exact regionSlices_disjoint _ 0 1280 1760 64 l.slots.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
  · rw [output, pfxRegion]
    exact regionSlices_disjoint _ 1664 64 1760 64 l.slots.ram.noWrap (by decide) (by change _ ≤ 2000; decide)
  · rw [a.link]
    exact even_add (by have := l.baseAligned; omega) 222 (by decide)

set_option maxRecDepth 16000 in
theorem contained {base root s scope msg n} (a : ABI base root s) (l : Layout base root s scope msg n)
    (text : Text base s) (pfx : ByteArray) (size : pfx.size = 64)
    (value : ∀ i : Fin pfx.size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = pfx[i.val]!.toBitVec) :
    Contained (admit a l text pfx size value).scope scope := by
  obtain ⟨frame, pfxRegion, count, msgArea, output⟩ := geometry a n
  have owned {off len p} (fit : off + len ≤ 1888) (hit : (regionSlice (rootFrame root) off len).Contains p) :
      scope.exclusive p := by
    apply l.owned p
    have ram : (workArea root).Valid := by
      change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
      simpa only [BitVec.add_zero] using
        (l.slots.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
    apply regionSlice_inside (workArea root) off len ram fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  have writable (p : Addr) (h : (admit a l text pfx size value).scope.exclusive p) : scope.exclusive p := by
    change (fullFrame s).Contains p ∨ (digestRegion s).Contains p at h
    exact h.elim (fun hit => owned (by decide : 0 + 1280 ≤ 1888) (frame ▸ hit))
      (fun hit => owned (by decide : 1664 + 64 ≤ 1888) (output ▸ hit))
  refine ⟨?_, writable⟩
  intro p h
  rcases h with shared | writes
  · change (prefixRegion s 8).Contains p ∨ (lengthRegion s).Contains p ∨
      (messageRegion s n).Contains p ∨ (wrapperRegion (base + 0x280#64)).Contains p ∨
      (shaRegion (base + 0x280#64)).Contains p at shared
    rcases shared with hit | hit | hit | hit | hit
    · exact .inr (owned (by decide : 1760 + 64 ≤ 1888) (pfxRegion ▸ hit))
    · exact l.count.holds p (count ▸ hit)
    · exact l.descriptor.holds p (msgArea ▸ hit)
    · exact l.wrapper p hit
    · exact l.sha p hit
  · exact .inr (writable p writes)

open Crypto.Ed25519.Hash.RISCV64 (PublicCall ScheduledResult hash_scheduled_matched)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)

theorem paired {base scopeL scopeR} (a b : NativeCall base)
    (same : PublicCall a.closeCall.toStreamingCall b.closeCall.toStreamingCall)
    (insideL : Contained a.scope scopeL) (insideR : Contained b.scope scopeR)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m a.cpu) (stateR : StateAgrees n b.cpu) :
    ∃ events nextL nextR u v,
      Progress scopeL envL tickL m a.cpu events nextL u ∧
      Progress scopeR envR tickR n b.cpu events nextR v ∧
      ScheduledResult a m nextL u ∧ ScheduledResult b n nextR v ∧
      events.length ≤ 20000 * a.message.bytes.size + 1365600 ∧
      (∀ e ∈ events, ∀ op ∈ e, CallAccess a.scope (Crypto.RISCV64.memoryEvent op)) ∧
      (∀ e ∈ events, ∀ op ∈ e, CallAccess b.scope (Crypto.RISCV64.memoryEvent op)) := by
  let l := insideL.environment envL tickL
  let r := insideR.environment envR tickR
  obtain ⟨events, nextL, nextR, u, v, runL, runR, resultL, resultR, ownL, ownR, count⟩ :=
    hash_scheduled_matched a b same l.schedule r.schedule 0 0 m n boardL boardR stateL stateR
  exact ⟨events, nextL, nextR, u, v,
    ⟨by simpa only [Nat.add_zero] using insideL.embed envL tickL runL, resultL.state, resultL.machine,
      fun e he op ho => insideL.access (ownL e he op ho)⟩,
    ⟨by simpa only [Nat.add_zero] using insideR.embed envR tickR runR, resultR.state, resultR.machine,
      fun e he op ho => insideR.access (ownR e he op ho)⟩,
    resultL, resultR, count, ownL, ownR⟩

end Crypto.Ed25519.Verify.RISCV64.Hash
