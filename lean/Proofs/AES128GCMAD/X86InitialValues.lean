import Proofs.AES128GCMAD.X86InitializedBlocks

namespace Crypto.AES128GCMAD.X86_64

set_option maxRecDepth 9000
set_option maxHeartbeats 3500000

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperStack ivBuffer blockAt clearedBlocks nonceMemory nonceFirst nonceLast
  storeNonce block_from_iv counter_from_iv)

attribute [local irreducible] blockAt Mem.writeSize Mem.readSize
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (gcmJ0)
open EthLib.Cryptography.Aes (inc)

private theorem nonce_bytes_kept {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (run : LinkedReplay (family base) call.authority call.cpu prior s)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (iv : s.regs.get .rbp = call.cpu.regs.get .rsi) :
    ∀ i : Fin 12, (clearedBlocks s).read (s.regs.get .rbp + BitVec.ofNat 64 i.val) = call.iv[i].toBitVec := by
  intro i
  let p := s.regs.get .rbp + BitVec.ofNat 64 i.val
  have here : (ivBuffer call.cpu).Contains p := by
    change (ivBuffer call.cpu).Contains (s.regs.get .rbp + BitVec.ofNat 64 i.val)
    rw [iv]
    exact caller_region_contains_offset _ call.ivAccess.valid i.val i.isLt
  have outside : ¬(workSlot (wrapperStack call.cpu) 704 64).Contains p :=
    fun hit => call.separate _ (.inl ((workspace_region call 704 64 (by decide)).2 _ hit)) (.inr (.inl here))
  have noWrite : ¬call.authority.writable p := fun hit => call.separate _ (call.permissions.write _ hit) (.inr (.inl here))
  exact (cleared_frame call stack p outside).trans ((run.keeps_unwritable p noWrite).trans (by change call.cpu.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i.val) = _; rw [iv]; exact call.ivEncoding i))

theorem initialized_ctr_and_j0 {base : Val} (call : Invocation base) {before s ready : Cpu} {prior : List Event}
    (run : LinkedReplay (family base) call.authority call.cpu prior s)
    (expanded : ExpansionResult call before s) (entered : FirstEncryptionReady call s ready) :
    blockAt ready.mem (wrapperStack call.cpu + 720#64) = gcmJ0 call.iv ∧
    blockAt ready.mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv) := by
  let cleared := clearedBlocks s
  let first := cleared.readSize .q (s.regs.get .rbp)
  let last := cleared.readSize .d (s.regs.get .rbp + 8#64)
  let sp := wrapperStack call.cpu
  let nonce := storeNonce cleared (sp + 720#64) first last 0x01000000#32
  let counter := storeNonce nonce (sp + 800#64) first last 0x02000000#32
  have memory : initializedBlockMemory s = (counter.writeSize .q (sp + 768#64) 0#64).writeSize .q (sp + 776#64) 0#64 := by
    unfold initializedBlockMemory nonceMemory counter nonce first last sp storeNonce
    simp only [nonceFirst, nonceLast, expanded.rsp, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  have encoded := nonce_bytes_kept call run expanded.rsp expanded.work.arguments.nonce
  constructor
  · rw [entered.memory, block_link_keep call _ 720 (by decide), memory,
      write_outside_block call 720 776 .q _ _ (by decide) (by decide) (by decide),
      write_outside_block call 720 768 .q _ _ (by decide) (by decide) (by decide)]
    unfold counter storeNonce
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [write_outside_block call 720 812 .d _ _ (by decide) (by decide) (by decide),
      write_outside_block call 720 808 .d _ _ (by decide) (by decide) (by decide),
      write_outside_block call 720 800 .q _ _ (by decide) (by decide) (by decide)]
    exact block_from_iv cleared cleared (sp + 720#64) (s.regs.get .rbp) call.iv encoded
  · rw [entered.memory, block_link_keep call _ 800 (by decide), memory,
      write_outside_block call 800 776 .q _ _ (by decide) (by decide) (by decide),
      write_outside_block call 800 768 .q _ _ (by decide) (by decide) (by decide)]
    exact counter_from_iv nonce cleared (sp + 800#64) (s.regs.get .rbp) call.iv encoded

theorem initialized_hash_accum {base : Val} (call : Invocation base) {before s ready : Cpu}
    (expanded : ExpansionResult call before s) (entered : FirstEncryptionReady call s ready) :
    blockAt ready.mem (wrapperStack call.cpu + 768#64) = Vector.replicate 16 0 := by
  rw [entered.memory, block_link_keep call _ 768 (by decide)]
  unfold initializedBlockMemory
  simp only [expanded.rsp]
  have zeroed := zero_block_stores call (nonceMemory {s with mem := clearedBlocks s, rip := s.rip + 96#64}) 768 (by decide)
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using zeroed

private theorem clear_tail {base : Val} (call : Invocation base) (indices : List Nat) (m : Mem)
    (later : ∀ i ∈ indices, 2 ≤ i ∧ i < 8) :
    let sp := wrapperStack call.cpu
    blockAt (indices.foldl (fun mem i => mem.writeSize .q (sp + BitVec.ofNat 64 (704 + 8 * i)) 0#64) m)
        (sp + 704#64) = blockAt m (sp + 704#64) := by
  induction indices generalizing m with
  | nil => rfl
  | cons i rest ih =>
    let sp := wrapperStack call.cpu
    let updated := m.writeSize .q (sp + BitVec.ofNat 64 (704 + 8 * i)) 0#64
    have ⟨left, right⟩ := later i List.mem_cons_self
    exact (ih updated (fun j h => later j (List.mem_cons_of_mem _ h))).trans
      (write_outside_block call 704 (704 + 8 * i) .q m 0#64 (by decide)
        (by change 704 + 8 * i + 8 ≤ 824; omega) (.inl (by omega)))

private theorem cleared_zero {base : Val} (call : Invocation base) {s : Cpu} (stack : s.regs.get .rsp = wrapperStack call.cpu) :
    blockAt (clearedBlocks s) (wrapperStack call.cpu + 704#64) = Vector.replicate 16 0 := by
  unfold clearedBlocks
  rw [stack, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons] at ⊢
  let sp := wrapperStack call.cpu
  let m := (s.mem.writeSize .q (sp + 704#64) 0#64).writeSize .q (sp + 712#64) 0#64
  have tail := clear_tail call [2, 3, 4, 5, 6, 7] m (by decide)
  have zeroed : blockAt m (sp + 704#64) = Vector.replicate 16 0 := by
    simpa only [m, sp, BitVec.add_assoc, BitVec.reduceAdd] using zero_block_stores call s.mem 704 (by decide)
  exact tail.trans zeroed

theorem initialized_zero {base : Val} (call : Invocation base) {before s ready : Cpu}
    (expanded : ExpansionResult call before s) (entered : FirstEncryptionReady call s ready) :
    blockAt ready.mem (wrapperStack call.cpu + 704#64) = Vector.replicate 16 0 := by
  rw [entered.memory, block_link_keep call _ 704 (by decide)]
  unfold initializedBlockMemory nonceMemory
  simp only [expanded.rsp]
  rw [write_outside_block call 704 776 .q _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 768 .q _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 812 .d _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 808 .d _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 800 .q _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 732 .d _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 728 .d _ _ (by decide) (by decide) (by decide),
    write_outside_block call 704 720 .q _ _ (by decide) (by decide) (by decide)]
  exact cleared_zero call expanded.rsp

end Crypto.AES128GCMAD.X86_64
