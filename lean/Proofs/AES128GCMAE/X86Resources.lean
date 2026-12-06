import Proofs.AES128GCMAE.X86Contract
import Proofs.Poly1305.X86MacStart

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta region_store_delta)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset stackRegion)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory)
open Crypto.X86_64 (byteView byteView_read64 Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (callerStack DataPermitted Readable Writable)
open Crypto.AES128CTR.X86_64 (data_read_of_region data_write_of_region literalRegion CtrLiteralsLoaded)
open Crypto.Reference (gcmRequired)

theorem input_header {base : Val} (call : Invocation base) : 24 ≤ call.inputExtent := by
  obtain ⟨header, _, offset, size⟩ := call.inputLayout
  have := call.inputSize
  omega

theorem aad_header {base : Val} (call : Invocation base) : 24 ≤ call.aadExtent := by
  obtain ⟨header, _, offset, size⟩ := call.aadLayout
  have := call.aadSize
  omega

theorem input_count {base : Val} (call : Invocation base) : (wrapperInputCount call.cpu).toNat = call.plaintext.bytes.size := by
  have valid := call.inputAccess.valid
  have smaller := call.inputSize
  obtain ⟨header, _, offset, size⟩ := call.inputLayout
  have bound : call.plaintext.bytes.size < 2 ^ 64 := by
    change _ + call.inputExtent ≤ 2 ^ 64 at valid
    omega
  unfold wrapperInputCount
  have count := call.inputEncoding.count
  simp only [inputBuffer] at count
  rw [byteView_read64, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem workspace_address (s : Cpu) : wrapperStack s = (callStack s).base + 664#64 := by
  simp [wrapperStack, callerStack, callStack, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem saved_address (s : Cpu) : savedBase s = (callStack s).base + 1488#64 := by
  simp [savedBase, callStack, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem stack_slot {base : Val} (call : Invocation base) (off len : Nat) (fits : off + len ≤ 1536) :
    (regionSlice (callStack call.cpu) off len).Valid ∧
      ∀ p, (regionSlice (callStack call.cpu) off len).Contains p → (callStack call.cpu).Contains p := by
  exact ⟨regionSlice_valid _ _ _ call.stackAccess.valid fits, regionSlice_inside _ _ _ call.stackAccess.valid fits⟩

theorem workspace_region {base : Val} (call : Invocation base) (off len : Nat) (fits : off + len ≤ 824) :
    let r : Region := ⟨wrapperStack call.cpu + BitVec.ofNat 64 off, len⟩
    r.Valid ∧ ∀ p, r.Contains p → (callStack call.cpu).Contains p := by
  change (⟨wrapperStack call.cpu + BitVec.ofNat 64 off, len⟩ : Region).Valid ∧ _
  rw [workspace_address]
  simp only [BitVec.add_assoc, ← show BitVec.ofNat 64 664 = 664#64 from rfl, ← BitVec.ofNat_add]
  exact stack_slot call (664 + off) len (by omega)

theorem stack_read {base : Val} (call : Invocation base) (off width : Nat) (fits : off + width ≤ 1536) :
    DataPermitted call.authority ⟨false, (callStack call.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  data_read_of_region _ _ call.stackAccess.valid call.stackAccess.read off width fits

theorem stack_write {base : Val} (call : Invocation base) (off width : Nat) (fits : off + width ≤ 1536) :
    DataPermitted call.authority ⟨true, (callStack call.cpu).base + BitVec.ofNat 64 off, width⟩ :=
  data_write_of_region _ _ call.stackAccess.valid call.stackAccess.write off width fits

theorem call_slot_write {base : Val} (call : Invocation base) {s : Cpu} (sp : s.regs.get .rsp = wrapperStack call.cpu) :
    DataPermitted call.authority ⟨true, s.regs.get .rsp - 8#64, 8⟩ := by
  rw [sp, workspace_address, show 664#64 = 656#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  exact stack_write call 656 8 (by decide)

theorem outside_saved {base : Val} (call : Invocation base) (p : Val) (outside : ¬(callStack call.cpu).Contains p) :
    48 ≤ (p - savedBase call.cpu).toNat := by
  have around := caller_outside_delta _ call.stackAccess.valid p outside
  rw [saved_address]
  exact region_store_delta _ _ _ _ _ (by decide : 1488 + 48 ≤ 1536) around

theorem wrapper_header_read {base : Val} (call : Invocation base) : WrapperHeaderRead call.cpu := by
  refine ⟨?_, ?_⟩
  · intro j
    apply outside_saved call
    intro stack
    have inside := caller_region_contains_offset _ call.inputAccess.valid (16 + j.val)
      (by have := input_header call; have := j.isLt; change 16 + j.val < call.inputExtent; omega)
    have atInput : (inputBuffer call.cpu call.inputExtent).Contains
        (call.cpu.regs.get .rdx + 16#64 + BitVec.ofNat 64 j.val) := by
      simpa only [inputBuffer, BitVec.ofNat_add, ← BitVec.add_assoc] using inside
    exact call.separate _ (.inl stack) (.inr (.inr (.inl atInput)))
  · intro j
    have inside := caller_region_contains_offset _ call.outputAccess.valid j.val
      (by have := call.headers; have := j.isLt; change j.val < call.outputExtent; omega)
    exact outside_saved call _ (fun stack => call.stackOutput _ ⟨stack, inside⟩)

theorem images_protected {base : Val} (call : Invocation base) (image : Image) (off : Nat) (fits : off < byteLength image.bytes) :
    call.scope.protected (image.address base + BitVec.ofNat 64 off) := by
  have present := caller_region_contains_offset _ (call.imageValid image) off fits
  exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨image, present⟩))))))

theorem literals_kept {base : Val} (call : Invocation base) {s : Cpu} {seen : List Event}
    (run : LinkedReplay (family base) call.authority call.cpu seen s) : CtrLiteralsLoaded (aesBase base) s.mem := by
  intro i
  have inside := caller_region_contains_offset _ call.literalsAllowed.valid i.val i.isLt
  exact (run.keeps_unwritable _ (call.literalsAllowed.immutable _ inside)).trans (call.literalsLoaded i)

end Crypto.AES128GCMAE.X86_64
