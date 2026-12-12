import Proofs.Ed25519Expand.X86Entry
import Proofs.SHA512Blocks.X86OrdinarySeed

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlices_disjoint
  regionSlice_inside stackRegion_slice frame_base_end)
open Crypto.SHA512Block.X86_64 (machineSeedCall_replays)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry Invocation LinkedImage Routine callMemory callScope
  returnRegion seedDescriptor logicalAuthority caller_granted AuthorityFlows)
open Crypto.Keccak256 (byteLength)

def Invocation.shaBase {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :=
  base + hashOffset c.windows

def Invocation.shaEntry {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :=
  expandSHAEntry c.windows c.cpu

theorem Invocation.shaData {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :
    ExpandHashEntryData c.windows c.cpu :=
  expandHashEntry_data c.prefix c.snapshot

theorem Invocation.callReturn {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :
    c.shaEntry.mem.readSize .q (c.shaEntry.regs.get .rsp) = base + 89#64 := by
  have call := machineSeedCall_replays expandDecode (expandImage c.windows) base c.granted
    (expandCallSite c.cpu) 84 (hashOffset c.windows - 89#64) (by decide)
    (expand_decodes c.windows).2.2.2.2.1 c.prefix.call
  exact call.returnWord.trans (by rw [c.prefix.call.site, BitVec.add_assoc]; rfl)

theorem Invocation.shaEntered {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :
    c.shaEntry.rip = c.shaBase ∧ c.shaEntry.ms = none := by
  have call := machineSeedCall_replays expandDecode (expandImage c.windows) base c.granted
    (expandCallSite c.cpu) 84 (hashOffset c.windows - 89#64) (by decide)
    (expand_decodes c.windows).2.2.2.2.1 c.prefix.call
  refine ⟨?_, call.live⟩
  change (expandSHAEntry c.windows c.cpu).rip = _
  rw [show (expandSHAEntry c.windows c.cpu).rip = _ from call.pc, c.prefix.call.site, BitVec.add_assoc, BitVec.add_assoc]
  rw [← BitVec.add_assoc (84#64) (5#64)]
  change base + (89#64 + (hashOffset c.windows - 89#64)) = _
  rw [BitVec.add_comm 89#64, BitVec.sub_add_cancel]
  rfl

theorem Invocation.shaMemory {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :
    (callMemory c.shaBase c.shaEntry 56).input = regionSlice (frameRegion c.cpu) 1040 56 ∧
    (callMemory c.shaBase c.shaEntry 56).digest = outputRegion c.cpu ∧
    (callMemory c.shaBase c.shaEntry 56).frame = regionSlice (frameRegion c.cpu) 0 1032 ∧
    (callMemory c.shaBase c.shaEntry 56).image = shaImage c.windows base ∧
    returnRegion c.shaEntry = regionSlice (frameRegion c.cpu) 1032 8 := by
  have data := c.shaData
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change (⟨c.shaEntry.regs.get .rdi, 56⟩ : Region) = _
    rw [show c.shaEntry.regs.get .rdi = _ from data.descriptor]
    exact (stackRegion_slice (c.cpu.regs.get .rsp) 1160 1040 56 (by decide)).symm
  · change (⟨c.shaEntry.regs.get .rsi, 64⟩ : Region) = _
    rw [show c.shaEntry.regs.get .rsi = _ from data.output]
    rfl
  · change (⟨c.shaEntry.regs.get .rsp - 1032#64, 1032⟩ : Region) = _
    rw [show c.shaEntry.regs.get .rsp = _ from data.stack, BitVec.sub_sub]
    exact (stackRegion_slice (c.cpu.regs.get .rsp) 1160 0 1032 (by decide)).symm
  · change (⟨c.shaEntry.regs.get .rsp, 8⟩ : Region) = _
    rw [show c.shaEntry.regs.get .rsp = _ from data.stack]
    exact (stackRegion_slice (c.cpu.regs.get .rsp) 1160 1032 8 (by decide)).symm

private theorem seedByte (seed : Vector UInt8 32) (i : Fin 32) :
    (seedDescriptor seed).bytes[i.val]! = seed[i.val] := by
  change (⟨seed.toArray⟩ : ByteArray)[i.val]! = seed[i.val]
  rw [getElem!_pos _ _ (by simpa only [ByteArray.size, Vector.size_toArray] using i.isLt)]
  rfl

theorem Invocation.encoded {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) :
    EncodedByteList (byteView c.shaEntry.mem) (c.shaEntry.regs.get .rdi) (seedDescriptor c.seed) := by
  have data := c.shaData
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← byteView_read64]; exact data.size
  · rw [← byteView_read64]; exact data.offset
  · rw [← byteView_read64]; simpa only [seedDescriptor, ByteArray.size, Vector.size_toArray] using data.length
  · intro i
    have fit : i.val < 32 := by simpa only [seedDescriptor, ByteArray.size, Vector.size_toArray] using i.isLt
    have idx : BitVec.ofNat 64 ((seedDescriptor c.seed).offset + i.val) =
        24#64 + BitVec.ofNat 64 i.val := by rw [BitVec.ofNat_add]; rfl
    rw [byteView_read, idx, ← BitVec.add_assoc, seedByte c.seed ⟨i.val, fit⟩]
    exact (data.seed ⟨i.val, fit⟩).trans (c.seedBytes ⟨i.val, fit⟩)

private theorem image_keep {windows base s t} (call : LinkedImage (base + hashOffset windows) s)
    (keeps : ∀ p, (shaImage windows base).Contains p → t.mem.read p = s.mem.read p)
    (valid : (shaImage windows base).Valid) : LinkedImage (base + hashOffset windows) t := by
  let addr := base + hashOffset windows
  have read (off : Nat) (fits : off < 2624) :
      t.mem.read (addr + BitVec.ofNat 64 off) = s.mem.read (addr + BitVec.ofNat 64 off) :=
    keeps _ (caller_region_contains_offset _ valid off fits)
  have code (off : Nat) (image : List (Array UInt8)) (fit : off + byteLength image ≤ 2624)
      (h : loaded image (addr + BitVec.ofNat 64 off) s) : loaded image (addr + BitVec.ofNat 64 off) t := by
    intro j hj
    change UInt8.ofBitVec (t.mem.read _) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, read (off + j) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
    exact h j hj
  have word (off : Nat) (fits : off + 8 ≤ 2624) :
      t.mem.readSize .q (addr + BitVec.ofNat 64 off) = s.mem.readSize .q (addr + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read (off + j) (by omega)
  refine ⟨?_, code 80 _ (by decide +kernel) call.initCode, code 176 _ (by decide +kernel) call.stream,
    code 496 _ (by decide +kernel) call.finish, code 784 _ (by decide +kernel) call.compress, ?_, ?_⟩
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      code 0 _ (by decide +kernel) (show loaded _ (addr + 0#64) s by simpa only [BitVec.add_zero] using call.wrapper)
  · intro i
    change t.mem.readSize .q (addr + 2560#64 + BitVec.ofNat 64 (8 * i.val)) = _
    have h := word (2560 + 8 * i.val) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h.trans (call.initial i)
  · intro i
    change t.mem.readSize .q (addr + 1920#64 + BitVec.ofNat 64 (8 * i.val)) = _
    have h := word (1920 + 8 * i.val) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
    exact h.trans (call.constants i)

theorem Invocation.callerEntry {base : Val} {windows : LinkProfile} (c : Crypto.Ed25519.Expand.X86_64.Invocation base windows) {events}
    (prelude : Replay c.windows base c.granted c.cpu events c.shaEntry) :
    CallerEntry c.shaBase c.shaEntry (seedDescriptor c.seed) 56 c.granted := by
  let m := callMemory c.shaBase c.shaEntry 56
  obtain ⟨input, output, stack, image, ret⟩ := c.shaMemory
  have rootInput {p} (hit : m.input.Contains p) : (frameRegion c.cpu).Contains p :=
    c.frameSlice 1040 56 (by decide) (input ▸ hit)
  have rootFrame {p} (hit : m.frame.Contains p) : (frameRegion c.cpu).Contains p :=
    c.frameSlice 0 1032 (by decide) (stack ▸ hit)
  have rootLink {p} (hit : (returnRegion c.shaEntry).Contains p) : (frameRegion c.cpu).Contains p :=
    c.frameSlice 1032 8 (by decide) (ret ▸ hit)
  have atStack : (c.shaEntry.regs.get .rsp).toNat + 128 = (c.cpu.regs.get .rsp).toNat := by
    rw [show c.shaEntry.regs.get .rsp = _ from c.shaData.stack]
    exact frame_base_end _ 128 (by have := c.stackSpace; omega)
  have atDescriptor : (c.shaEntry.regs.get .rdi).toNat + 120 = (c.cpu.regs.get .rsp).toNat := by
    rw [show c.shaEntry.regs.get .rdi = _ from c.shaData.descriptor]
    exact frame_base_end _ 120 (by have := c.stackSpace; omega)
  have stackRead {p} (hit : (frameRegion c.cpu).Contains p) : c.granted.readable p :=
    ⟨.inr (.inr hit), c.readFrame p hit⟩
  refine ⟨?_, c.encoded, image_keep c.shaCode (fun p h => prelude.keepsShared c p (.inr (.inr (.inr h)))) c.shaValid,
    fun p hit => .inr (image ▸ hit), ?_, by have := c.stackSpace; omega, by have := c.stackAligned; omega,
    ?_, fun p hit => stackRead (rootLink hit), ?_, ?_, ?_, c.shaEntered.1, c.shaEntered.2⟩
  · refine {
      layout := by simp [Crypto.Reference.ByteList.WellFormed, seedDescriptor, ByteArray.size]
      sizeFits := by change 56 < 2^64; decide
      extent := by change 56 ≤ 56; exact le_rfl
      inputValid := ?_
      digestValid := output.symm ▸ c.outputValid
      frameValid := ?_
      imageValid := image.symm ▸ c.shaValid
      inputAligned := ?_
      digestAligned := ?_
      digestInput := ?_
      digestFrame := ?_
      digestImage := ?_
      frameInput := ?_
      frameImage := ?_
      inputRead := fun p hit => stackRead (rootInput hit)
      frameRead := fun p hit => stackRead (rootFrame hit)
      imageRead := ?_
      frameWrite := fun p hit => .inr (rootFrame hit)
      digestWrite := fun p hit => .inl (output ▸ hit) }
    · rw [input]; exact regionSlice_valid _ _ _ c.frameValid (by change 1040 + 56 ≤ 1160; decide)
    · rw [stack]; exact regionSlice_valid _ _ _ c.frameValid (by change 0 + 1032 ≤ 1160; decide)
    · change (c.shaEntry.regs.get .rdi).toNat % 8 = 0
      have := c.stackAligned
      omega
    · change (c.shaEntry.regs.get .rsi).toNat % 8 = 0
      rw [show c.shaEntry.regs.get .rsi = _ from c.shaData.output]
      exact c.outputAligned
    · intro p ⟨a, b⟩
      exact c.outputFrame p ⟨output ▸ a, rootInput b⟩
    · intro p ⟨a, b⟩
      exact c.outputFrame p ⟨output ▸ a, rootFrame b⟩
    · intro p ⟨a, b⟩
      exact c.outputSHA p ⟨output ▸ a, image ▸ b⟩
    · rw [stack, input]
      exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by decide) (by change 1040 + 56 ≤ 1160; decide)
    · intro p ⟨a, b⟩
      exact c.frameSHA p ⟨rootFrame a, image ▸ b⟩
    · intro p hit
      exact ⟨.inl (.inr (.inr (.inr (image ▸ hit)))), c.readSHA p (image ▸ hit)⟩
  · intro p admissible
    apply c.canon
    rcases admissible with ((src | text) | lr) | (dst | frame)
    · exact .inr (.inr (rootInput src))
    · exact .inl (.inr (.inr (.inr (image ▸ text))))
    · exact .inr (.inr (rootLink lr))
    · exact .inr (.inl (output ▸ dst))
    · exact .inr (.inr (rootFrame frame))
  · rw [ret]
    exact regionSlice_valid _ _ _ c.frameValid (by change 1032 + 8 ≤ 1160; decide)
  · intro p ⟨a, b⟩
    exact regionSlices_disjoint _ 0 1032 1032 8 c.frameValid (by decide) (by change 1032 + 8 ≤ 1160; decide)
      p ⟨stack ▸ b, ret ▸ a⟩
  · intro p ⟨a, b⟩
    exact c.outputFrame p ⟨output ▸ b, rootLink a⟩
  · rw [c.callReturn]
    have inside := caller_region_contains_offset _ c.rootValid 89
      (by change 89 < byteLength (expandImage windows); cases windows <;> decide +kernel)
    exact c.canon _ (.inl (.inr (.inr (.inl inside))))

end Crypto.Ed25519.Expand.X86_64
