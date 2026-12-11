import Proofs.SHA512Update.ARM64RefillReference
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ChaCha20 (readBytes)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain update)

def descriptorRegion (s : Arm64.State) (extent : Nat) : Region := ⟨s.readReg64 .x1, extent⟩

structure CallerMemory (base : Word) (entry : Arm64.State) (message : ByteList) (extent : Nat) : Prop where
  pc : entry.pc = base
  live : entry.status = .Running
  spAligned : entry.spAligned = true
  stackSpace : 752 ≤ entry.sp.toNat
  contextAligned : (entry.readReg64 .x0).toNat % 8 = 0
  descriptorAligned : (entry.readReg64 .x1).toNat % 8 = 0
  frameValid : (initialFrame entry).Valid
  contextValid : (initialContext entry).Valid
  descriptorValid : (descriptorRegion entry extent).Valid
  extentFits : extent < 2^64
  imageValid : (codeRegion base).Valid
  messageFits : message.size ≤ extent
  layout : message.WellFormed
  encoded : EncodedByteList entry.mem (entry.readReg64 .x1) message
  contextFrame : (initialContext entry).Disjoint (initialFrame entry)
  contextDescriptor : (initialContext entry).Disjoint (descriptorRegion entry extent)
  contextImage : (initialContext entry).Disjoint (codeRegion base)
  frameDescriptor : (initialFrame entry).Disjoint (descriptorRegion entry extent)
  frameImage : (initialFrame entry).Disjoint (codeRegion base)
  contextRead : ∀ p, (initialContext entry).Contains p → entry.mem.canRead p 1 = true
  contextWrite : ∀ p, (initialContext entry).Contains p → entry.mem.canWrite p 1 = true
  frameRead : ∀ p, (initialFrame entry).Contains p → entry.mem.canRead p 1 = true
  frameWrite : ∀ p, (initialFrame entry).Contains p → entry.mem.canWrite p 1 = true
  descriptorRead : ∀ p, (descriptorRegion entry extent).Contains p → entry.mem.canRead p 1 = true
  imageRead : ∀ p, (codeRegion base).Contains p → entry.mem.canRead p 1 = true
  updateCode : (program base).CodeLoaded entry.mem
  blockCode : (blockProgram (base + 544#64)).CodeLoaded entry.mem
  single : entry.mem.read64 (base + 2184#64) = 1#64
  table : ∀ i : Fin 80, entry.mem.read64 (base + 1480#64 + wordOffset i.val) = roundConstant i

private theorem save_slice (s : Arm64.State) : saveArea s = regionSlice (initialFrame s) 640 112 := by
  have address : s.sp - 112#64 = s.sp - 752#64 + 640#64 := by bv_omega
  exact congrArg (fun p => (⟨p, 112⟩ : Region)) address

private theorem save_inside {s : Arm64.State} (valid : (initialFrame s).Valid) (p : Word)
    (saved : (saveArea s).Contains p) : (initialFrame s).Contains p := by
  rw [save_slice] at saved
  exact regionSlice_inside _ _ _ valid (by change 752 ≤ 752; decide) _ saved

theorem CallerMemory.opening {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) : Opening base entry := by
  have header : 24 ≤ extent := by have := g.layout.1; have := g.layout.2.2.1; have := g.messageFits; omega
  refine ⟨g.pc, g.updateCode, g.live, g.spAligned, g.stackSpace, g.frameValid, ?_,
    g.contextValid, ?_, g.frameWrite, ?_⟩
  · rw [save_slice]
    exact regionSlice_valid _ _ _ g.frameValid (by change 752 ≤ 752; decide)
  · exact fun p both => g.contextFrame p ⟨both.1, save_inside g.frameValid p both.2⟩
  · exact ⟨caller_region_read _ _ g.descriptorValid g.descriptorRead 8 8 (by exact Nat.le_trans (by decide) header),
      caller_region_read _ _ g.descriptorValid g.descriptorRead 16 8 header,
      caller_region_read _ _ g.contextValid g.contextRead 64 8 (by change 72 ≤ 200; decide),
      caller_region_write _ _ g.contextValid g.contextWrite 64 8 (by change 72 ≤ 200; decide)⟩

theorem CallerMemory.descriptor {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) : DescriptorPlacement entry := by
  have header : 24 ≤ extent := by have := g.layout.1; have := g.layout.2.2.1; have := g.messageFits; omega
  have away (off : Nat) (fit : off < extent) (p : Word)
      (atOffset : p = (descriptorRegion entry extent).base + BitVec.ofNat 64 off) :
      ¬ (saveArea entry).Contains p := by
    intro saved
    exact g.frameDescriptor p ⟨save_inside g.frameValid p saved, atOffset ▸
      caller_region_contains_offset _ g.descriptorValid _ fit⟩
  constructor
  · intro i
    exact away (8 + i.val) (by have := i.isLt; omega) _ (by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl)
  · intro i
    exact away (16 + i.val) (by have := i.isLt; omega) _ (by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl)

theorem CallerMemory.payload_count {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) : (messageCount entry).toNat = message.bytes.size := by
  have bound : message.bytes.size < 2^64 := by have := g.layout.2.2.2; have := g.messageFits; have := g.extentFits; omega
  rw [messageCount, g.encoded.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem CallerMemory.payload_slice {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) :
    payloadRegion entry = regionSlice (descriptorRegion entry extent) message.offset message.bytes.size := by
  unfold payloadRegion messageStart regionSlice
  rw [g.payload_count, g.encoded.offset]
  rfl

theorem CallerMemory.updateMemory {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) : UpdateMemory entry := by
  have span : message.offset + message.bytes.size ≤ extent := by
    have := g.layout.2.2.2
    have := g.layout.2.2.1
    have := g.messageFits
    omega
  have inside (p : Word) (h : (payloadRegion entry).Contains p) : (descriptorRegion entry extent).Contains p :=
    regionSlice_inside _ _ _ g.descriptorValid span p (g.payload_slice ▸ h)
  refine ⟨g.payload_slice ▸ regionSlice_valid _ _ _ g.descriptorValid span, ?_, ?_, ?_, g.contextWrite, ?_⟩
  · exact fun p h => g.contextDescriptor p ⟨h.1, inside p h.2⟩
  · exact fun p h => g.frameDescriptor p ⟨save_inside g.frameValid p h.1, inside p h.2⟩
  · exact fun p h => g.descriptorRead p (inside p h)
  · exact fun p h => g.frameRead p (save_inside g.frameValid p h)

theorem CallerMemory.updateImage {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) : UpdateImage base entry :=
  ⟨g.imageValid, g.contextImage, g.frameImage, g.contextFrame, g.contextRead, g.frameRead,
    g.imageRead, g.blockCode, g.single, g.table⟩

theorem CallerMemory.payload_matches {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent) : readPayload entry = message.bytes.data := by
  apply Array.ext
  · rw [payload_size, g.payload_count]
    rfl
  · intro i source fit
    have bound : i < message.bytes.size := fit
    have same := g.encoded.bytes ⟨i, bound⟩
    rw [getElem!_pos message.bytes i bound] at same
    apply UInt8.toBitVec_inj.mp
    change ((readBytes entry.mem (messageStart entry) (messageCount entry).toNat)[i]'(by simpa only [payload_size] using source)).toBitVec = _
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
    unfold messageStart
    rw [g.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same

private theorem same_update_bytes (input : Crypto.Reference.SHA512Final.Input)
    {a b : Array UInt8} (equal : a = b)
    (fitA : input.count.toNat + a.size < 2^64) (fitB : input.count.toNat + b.size < 2^64) :
    (update input a fitA).2 = (update input b fitB).2 := by
  subst b
  rfl

theorem CallerMemory.short_update {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (g : CallerMemory base entry message extent)
    (short : (oldCount entry).toNat % 128 + message.bytes.size < 128)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let out := shortOutput entry
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (saveArea entry).Contains p →
        8 ≤ (p - (ctx + 64#64)).toNat →
        message.bytes.size ≤ (p - (ctx + 72#64 + fill entry)).toNat →
        out.mem.cells p = entry.mem.cells p) := by
  let ctx := entry.readReg64 .x0
  let input := readInput entry.mem ctx
  let out := shortOutput entry
  have noBlocks : (fill entry).toNat + (messageCount entry).toNat < 128 := by
    rwa [fill_size, g.payload_count]
  have payload := g.payload_matches
  have fitObserved : input.count.toNat + (readPayload entry).size < 2^64 := by rw [payload]; exact fit
  obtain ⟨path, abi, state, chain, framed⟩ :=
    short_update_matches_ethereum g.opening g.descriptor g.updateMemory noBlocks fitObserved
  have same : (update input (readPayload entry) fitObserved).2 = (updateByteList input message fit).2 :=
    same_update_bytes input payload fitObserved fit
  have result : StateMatches out.mem ctx (updateByteList input message fit).2 := same ▸ state
  rw [payload] at chain
  exact ⟨path, abi, result, chain, fun p a b c => framed p a b (g.payload_count.symm ▸ c)⟩

end Crypto.SHA512Update.ARM64
