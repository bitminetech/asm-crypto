import Proofs.Ed25519Verify.ARM64RootDecode
import Proofs.Ed25519Sign.ARM64HashSchedule

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference (ByteList)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile linkedProgram shaRegion InitLinkMemory UpdateLinkMemory
  ClosingCall OpeningMemory openingFrame prefixRegion countRegion hashScope)
open Crypto.Ed25519.Sign.ARM64 (HashLink HashMessage)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  readGrant_slice)

def hashBase (base : BitVec 64) := base + 0x240#64

structure PrefixAt (s : State) (bytes : ByteArray) : Prop where
  width : bytes.size = 64
  value : ∀ i : Fin bytes.size, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = bytes[i.val]!.toBitVec

structure HashCount (s : State) (root : BitVec 64) : Prop where
  fits : (countRegion s).Valid
  separate : (localFrame root).Disjoint (countRegion s)
  readable : ∀ p, (countRegion s).Contains p → s.mem.canRead p 1 = true
  count : s.mem.read64 (s.readReg64 .x1) = 64#64

private theorem opening_inside_signer {root : BitVec 64} {s : State}
    (depth : s.sp = root - 704#64) (stack : Stack root s.mem) (p : BitVec 64)
    (hit : (openingFrame s).Contains p) :
    (Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64)).Contains p := by
  let region := Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64)
  have eq : region = regionSlice (localFrame root) 0 1792 := by
    change (⟨root - 128#64 - 1792#64, 1792⟩ : Region) = ⟨root - 1920#64 + 0#64, 1792⟩
    rw [BitVec.sub_sub, BitVec.add_zero]
    rfl
  have frame : regionSlice (localFrame root) 128 1088 = openingFrame s :=
    childSlice depth (n := 1088) (by decide)
  change region.Contains p
  rw [eq]
  apply regionSlice_inside (regionSlice (localFrame root) 0 1792) 128 1088
    (stack.slice 0 1792 (by decide)).1 (by decide : 128 + 1088 ≤ 1792)
  rw [← frame] at hit
  simpa [regionSlice] using hit

structure HashOperands (s : State) (root : BitVec 64) : Prop where
  depth : s.sp = root - 704#64
  stack : Stack root s.mem
  prefixData : s.readReg64 .x0 = s.sp + 448#64
  digest : s.readReg64 .x3 = s.sp + 384#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
def hash_admit {profile : LinkProfile} {child root : BitVec 64} {s : State} {bytes : ByteArray}
    {message : ByteList} {extent : Nat}
    (pc : s.pc = child) (live : s.status = .Running)
    (args : HashOperands s root) (prefixData : PrefixAt s bytes) (count : HashCount s root)
    (input : HashMessage s.mem (s.readReg64 .x2) (root - 128#64) message extent)
    (link : HashLink profile child (root - 128#64) s.mem) : ClosingCall profile child := by
  have frame : regionSlice (localFrame root) 128 1088 = openingFrame s :=
    childSlice args.depth (n := 1088) (by decide)
  have prefixEq : regionSlice (localFrame root) 1664 64 = prefixRegion s 8 := by
    have start := rootSlice args.depth 448 64
    rw [start, prefixRegion, args.prefixData]
    rfl
  have digestEq : regionSlice (localFrame root) 1600 64 = (⟨s.readReg64 .x3, 64⟩ : Region) := by
    rw [rootSlice args.depth 384 64, args.digest]
    rfl
  have frameQ := args.stack.slice 128 1088 (by decide)
  have pfxQ := args.stack.slice 1664 64 (by decide)
  have dstQ := args.stack.slice 1600 64 (by decide)
  have full := stackRegion_valid root 1920 args.stack.space
  have frameInside (p : BitVec 64) (hit : (openingFrame s).Contains p) := frameQ.2.1 p (frame ▸ hit)
  have digestInside (p : BitVec 64) (hit : (⟨s.readReg64 .x3, 64⟩ : Region).Contains p) :
      (Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64)).Contains p := by
    have old : Crypto.Ed25519.Sign.ARM64.localFrame (root - 128#64) =
        regionSlice (localFrame root) 0 1792 := by
      change (⟨root - 128#64 - 1792#64, 1792⟩ : Region) = ⟨root - 1920#64 + 0#64, 1792⟩
      rw [BitVec.sub_sub, BitVec.add_zero]
      rfl
    rw [old]
    apply regionSlice_inside (regionSlice (localFrame root) 0 1792) 1600 64
      (args.stack.slice 0 1792 (by decide)).1 (by decide : 1600 + 64 ≤ 1792)
    rw [← digestEq] at hit
    simpa [regionSlice] using hit
  have opening : OpeningMemory s 8 := by
    refine ⟨by decide, ?_, ?_, count.count, prefixEq ▸ pfxQ.1, count.fits, ?_,
      disjoint_subsets count.separate frameInside (fun _ h => h), count.readable,
      prefixEq ▸ pfxQ.2.2.1, frame ▸ frameQ.2.2.2⟩
    · rw [args.depth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        change 704 ≤ root.toNat
        have := args.stack.space
        omega))]
      change 1088 ≤ root.toNat - 704
      have := args.stack.space
      omega
    · rw [args.depth]
      exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 704 (by have := args.stack.space; omega) (by decide)
        args.stack.aligned
    · rw [← frame, ← prefixEq]
      exact regionSlices_disjoint _ 128 1088 1664 64 full (by decide) (by change 1664 + 64 ≤ 1920; decide)
  have init : InitLinkMemory profile child s :=
    ⟨link.shaValid, disjoint_subsets link.shaSeparate (opening_inside_signer args.depth args.stack) (fun _ h => h),
      link.aligned, readGrant_slice _ _ _ _ link.shaValid (by change 2280 + 64 ≤ 2352; decide) link.shaRead,
      link.iv, link.init⟩
  have update : UpdateLinkMemory profile child s :=
    ⟨link.shaValid, link.shaRead, link.updateText, link.blockText, link.single, link.table⟩
  refine {
    cpu := s, words := 8, prefixBytes := bytes, message := message, extent := extent
    pc := pc, live := live, code := link.text, opening := opening, initLink := init, update := update
    prefixWidth := prefixData.width, prefixValue := prefixData.value, frameRead := frame ▸ frameQ.2.2.1
    messageValid := input.valid, extentFits := input.extentFits, messageAligned := input.aligned
    messageLayout := input.layout, messageSize := input.size, messageValue := input.encoded
    messageRead := input.readable
    messageFrame := disjoint_subsets input.separate (opening_inside_signer args.depth args.stack) (fun _ h => h)
    fit := by rw [prefixData.width]; exact input.countFits
    finalCode := link.final
    digestValid := digestEq ▸ dstQ.1
    digestFrame := ?_
    digestImage := disjoint_subsets link.shaSeparate digestInside (fun _ h => h)
    digestWrite := digestEq ▸ dstQ.2.2.2 }
  rw [← frame, ← digestEq]
  exact fun p hit => regionSlices_disjoint _ 128 1088 1600 64 full (by decide)
    (by change 1600 + 64 ≤ 1920; decide) p ⟨hit.2, hit.1⟩

end Crypto.Ed25519.Verify.ARM64
