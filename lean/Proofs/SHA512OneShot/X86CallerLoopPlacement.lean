import Proofs.SHA512OneShot.X86LoopBlockAdmission
import Proofs.SHA512OneShot.X86CallerBlockLoop

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.X86_64 (blockImage frameCount)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

private theorem blockText {base s t m extent auth} (call : CallerEntry base s m extent auth)
    (kept : ∀ p, 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat → t.mem.read p = s.mem.read p) :
    loaded blockImage (base + 672#64) t := by
  intro j fits
  let p := base + 672#64 + BitVec.ofNat 64 j
  have inside : (callMemory base s extent).image.Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 672 = 672#64 from rfl, ← BitVec.ofNat_add]
    have width : byteLength blockImage + 672 ≤ 2512 := by decide +kernel
    exact caller_region_contains_offset _ call.memory.imageValid _ (by change 672 + j < 2512; omega)
  have unchanged := kept p (call.memory.frame_outside (.inr (.inr inside)))
  change UInt8.ofBitVec (t.mem.read p) = _
  rw [unchanged]
  exact call.image.compress j fits

private theorem blockSource {base s t m extent auth} (call : CallerEntry base s m extent auth)
    (i : Fin (messageBlocks m.bytes.data).length) (site : BlockSiteAt base s m i t) :
    ∀ j < 128, canonical (t.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (t.regs.get .rsi + BitVec.ofNat 64 j) := by
  intro j fit
  rw [site.source, BitVec.add_assoc, ← BitVec.ofNat_add]
  have blockFits : i.val < m.bytes.size / 128 := by simpa [messageBlocks_length] using i.isLt
  let p := s.regs.get .rdi + BitVec.ofNat 64 m.offset + BitVec.ofNat 64 (128 * i.val + j)
  have member : ((callMemory base s extent).payload m).Contains p :=
    caller_region_contains_offset _ call.memory.payload_valid _ (by change 128 * i.val + j < m.bytes.size; omega)
  exact ⟨call.canonical p (.inl (.inl (.inl (call.memory.payload_inside member)))), .inl (.inr (.inl member))⟩

set_option maxRecDepth 8192 in
private noncomputable def suffixPlacement {base s m extent auth} (call : CallerEntry base s m extent auth)
    (n k : Nat) (size : k + n = (messageBlocks m.bytes.data).length) (t : Cpu)
    (site : ∀ hk : k < (messageBlocks m.bytes.data).length, BlockSiteAt base s m ⟨k, hk⟩ t)
    (count : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 n) :
    LoopPlacement (base + 672#64) (logicalAuthority base s m extent) n t := by
  induction n generalizing k t with
  | zero => exact ()
  | succ n ih =>
    let blocks := messageBlocks m.bytes.data
    have index : k < blocks.length := by change k + (n + 1) = blocks.length at size; omega
    let i : Fin blocks.length := ⟨k, index⟩
    have place := site index
    have ready := blockOperandFromSite call place
    have count' : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 n + 1#64 := by
      simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add] using count
    have one := runBlock_hash t (blocks.get i) ready (BitVec.ofNat 64 n) place.live count'
    have fits : blocks.length < 2^64 := by
      unfold blocks
      rw [messageBlocks_length]
      change m.bytes.size / 128 < 2^64
      have := call.memory.countFits
      omega
    have sizeNext : k + 1 + n = blocks.length := by
      change k + (n + 1) = blocks.length at size
      omega
    have next (present : k + 1 < blocks.length) : BlockSiteAt base s m ⟨k + 1, present⟩ (runBlock t) := by
      have positive : BitVec.ofNat 64 n ≠ 0#64 := by
        intro zero
        have value := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at value
        change n = 0 at value
        omega
      exact blockSite_next place positive one present
    exact ⟨blockPlacement call ready (BitVec.ofNat 64 n) count' place.pc place.live place.stack place.hash
      (blockText call place.outside) (blockSource call i place), ih (k + 1) sizeNext _ next one.count⟩

set_option maxRecDepth 8192 in
noncomputable def callerLoopPlacement {base s m extent auth} (call : CallerEntry base s m extent auth)
    (present : messageBlocks m.bytes.data ≠ []) :
    LoopPlacement (base + 672#64) (logicalAuthority base s m extent) (messageBlocks m.bytes.data).length
      (callerBlockStart s m) := by
  let blocks := messageBlocks m.bytes.data
  have first := callerBlockStart_site call present
  have ready : ∀ h : 0 < blocks.length, BlockSiteAt base s m ⟨0, h⟩ (callerBlockStart s m) := by
    intro h
    refine ⟨first.pc, first.stack, first.hash, ?_, first.live, first.outside⟩
    change (callerBlockStart s m).regs.get .rsi = s.regs.get .rdi + BitVec.ofNat 64 m.offset + 0#64
    rw [BitVec.add_zero]
    exact first.source
  exact suffixPlacement call blocks.length 0 (Nat.zero_add _) _ ready first.count

end Crypto.SHA512OneShot.X86_64
