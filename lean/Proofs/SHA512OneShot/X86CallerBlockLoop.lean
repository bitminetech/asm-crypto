import Proofs.SHA512OneShot.X86CallerBlockOperand
import Proofs.SHA512OneShot.BlockSuffix

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.X86_64 (frameCount hashAddress)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.X86_64 (byteView_read)

private theorem nextSite {base : Val} {s t : Cpu} {m : ByteList}
    {i : Fin (messageBlocks m.bytes.data).length} (site : BlockSiteAt base s m i t)
    {n : Nat} (nz : BitVec.ofNat 64 n ≠ 0#64)
    (step : BlockResult t (runBlock t) ((messageBlocks m.bytes.data).get i) (BitVec.ofNat 64 n))
    (bound : i.val + 1 < (messageBlocks m.bytes.data).length) :
    BlockSiteAt base s m ⟨i.val + 1, bound⟩ (runBlock t) := by
  refine ⟨?_, step.stack.trans site.stack, step.context.trans site.hash, ?_, step.live, ?_⟩
  · rw [show (runBlock t).rip = _ from step.cursor, if_neg nz, BitVec.add_zero, site.pc]
  · rw [show (runBlock t).regs.get .rsi = _ from step.source, site.source, BitVec.add_assoc,
      ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
    simp [Nat.mul_add]
  · intro p outside
    have sp : t.regs.get .rsp = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 0 := by
      rw [site.stack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hp : hashAddress t = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 768 := by
      rw [show hashAddress t = _ from site.hash]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have schedule : 648 ≤ (p - t.regs.get .rsp).toNat := by
      rw [sp]
      exact Crypto.SHA512OneShot.frameOffset _ _ 0 1032 648 (by decide) (by decide) outside
    have hash : 64 ≤ (p - hashAddress t).toNat := by
      rw [hp]
      exact Crypto.SHA512OneShot.frameOffset _ _ 768 1032 64 (by decide) (by decide) outside
    have keep := read8_of_cell p (step.outside p schedule hash)
    rw [byteView_read, byteView_read] at keep
    exact keep.trans (site.outside p outside)

theorem blockSite_next {base : Val} {s t : Cpu} {m : ByteList}
    {i : Fin (messageBlocks m.bytes.data).length} (site : BlockSiteAt base s m i t)
    {n : Nat} (nz : BitVec.ofNat 64 n ≠ 0#64)
    (step : BlockResult t (runBlock t) ((messageBlocks m.bytes.data).get i) (BitVec.ofNat 64 n))
    (bound : i.val + 1 < (messageBlocks m.bytes.data).length) :
    BlockSiteAt base s m ⟨i.val + 1, bound⟩ (runBlock t) :=
  nextSite site nz step bound

set_option maxRecDepth 8192 in
private theorem suffixInputs {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (n k : Nat) (size : k + n = (messageBlocks m.bytes.data).length)
    (t : Cpu) (site : ∀ hk : k < (messageBlocks m.bytes.data).length, BlockSiteAt base s m ⟨k, hk⟩ t)
    (count : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 n) :
    LoopInputs ((messageBlocks m.bytes.data).drop k) t := by
  induction n generalizing k t with
  | zero =>
    have atEnd : k = (messageBlocks m.bytes.data).length := by omega
    rw [atEnd, List.drop_length]
    exact True.intro
  | succ n ih =>
    let blocks := messageBlocks m.bytes.data
    have index : k < blocks.length := by change k + (n + 1) = blocks.length at size; omega
    let i : Fin blocks.length := ⟨k, index⟩
    have ready := blockOperandFromSite call (site index)
    have count' : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 n + 1#64 := by
      simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add] using count
    have one := runBlock_hash t (blocks.get i) ready (BitVec.ofNat 64 n) (site index).live count'
    have fits : blocks.length < 2^64 := by
      unfold blocks
      rw [messageBlocks_length]
      have h := call.memory.countFits
      change m.bytes.size / 128 < 2^64
      omega
    have sizeNext : k + 1 + n = blocks.length := by
      change k + (n + 1) = blocks.length at size
      omega
    have next (present : k + 1 < blocks.length) :
        BlockSiteAt base s m ⟨k + 1, present⟩ (runBlock t) := by
      have positive : BitVec.ofNat 64 n ≠ 0#64 := by
        intro zero
        have value := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at value
        change n = 0 at value
        omega
      exact nextSite (site index) positive one present
    change LoopInputs (blocks.drop i.val) t
    rw [drop_block_cons blocks i]
    exact ⟨ready, ih (k + 1) sizeNext _ next one.count⟩

set_option maxRecDepth 8192 in
theorem callerBlockLoop {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : messageBlocks m.bytes.data ≠ []) :
    LoopInputs (messageBlocks m.bytes.data) (callerBlockStart s m) := by
  let blocks := messageBlocks m.bytes.data
  have first := callerBlockStart_site call present
  have ready : ∀ h : 0 < blocks.length, BlockSiteAt base s m ⟨0, h⟩ (callerBlockStart s m) := by
    intro h
    refine ⟨first.pc, first.stack, first.hash, ?_, first.live, first.outside⟩
    change (callerBlockStart s m).regs.get .rsi =
      s.regs.get .rdi + BitVec.ofNat 64 m.offset + 0#64
    rw [BitVec.add_zero]
    exact first.source
  exact suffixInputs call blocks.length 0 (Nat.zero_add _) _ ready first.count

end Crypto.SHA512OneShot.X86_64
