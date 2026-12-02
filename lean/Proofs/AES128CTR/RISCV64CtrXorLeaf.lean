import Proofs.AES128CTR.RISCV64CtrPayload

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Schedule aes128CtrXor)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_stack caller_return_pc caller_return_memory
  frameSlotAddress savedOffset savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlot_mem aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (address_delta region_store_delta read8_of_cell)

def ctrXorBody (s : CPU) : CPU := ctrXorBeforeReturn (ctrXorStart s)
def executeCtrXor (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute (callerLeave 64) (ctrXorBody s)

structure CtrXorLeafAccess (s : CPU) (schedule : AES128Schedule) : Prop where
  counter : CtrCounterRead s
  payload : CtrPayloadSeparation (ctrXorStart s)
  iterations : CtrBatchesAccess (ctrXorStart s) schedule (ctrBatches (ctrXorStart s))
  sourceOutsideSaves : ∀ i < (s.reg 14#5).toNat, 104 ≤ (atByte (s.reg 12#5) i - savedBase s).toNat
  savedOutsideOutput : ∀ (i : Fin 13) (j : Fin 8), (s.reg 14#5).toNat ≤
    (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.reg 13#5).toNat

private theorem ctr_saved_base (s : CPU) : savedBase s = ctrXorStack s + 64#64 := by
  unfold savedBase ctrXorStack reservedStack
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem ctr_save_outside_batch (s opened : CPU) (stack : opened.reg 2#5 = ctrXorStack s) (i : Fin 13) (j : Fin 8) :
    OutsideCtrBatch opened (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · rw [stack, ctr_saved_base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · have floor : savedBase s = (ctrXorStack s - 432#64) + BitVec.ofNat 64 496 := by
      rw [ctr_saved_base]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [stack, floor, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

structure CtrXorLeafResult (s out : CPU) (schedule : AES128Schedule) (input : ByteArray) : Prop where
  payload : ∀ (i : Nat) (h : i < input.size),
    let mode := if s.reg 15#5 = 0#64 then Crypto.Reference.CTRIncrement.full else .low32
    let expected := aes128CtrXor schedule (readCounter s.mem (s.reg 11#5)).block input mode
    out.mem.read8 (atByte (s.reg 13#5) i) = (expected[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec
  stack : out.reg 2#5 = s.reg 2#5
  link : out.pc = s.reg 1#5
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : ∀ p, input.size ≤ (p - s.reg 13#5).toNat → 608 ≤ (p - (ctrXorStack s - 432#64)).toNat →
    out.mem.cells p = s.mem.cells p

attribute [local irreducible] ctrXorStart ctrXorBeforeReturn runCtrBatches Crypto.Poly1305.RISCV64.execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem ctr_xor_leaf_effect (base : BitVec 64) (s : CPU) (schedule : AES128Schedule) (input : ByteArray)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0) (ret : (s.reg 1#5).toNat % 2 = 0)
    (length : input.size = (s.reg 14#5).toNat)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read8 (atByte (s.reg 12#5) i) = input[i].toBitVec)
    (access : CtrXorLeafAccess s schedule) :
    CtrXorLeafResult s (executeCtrXor s) schedule input := by
  have initialized := ctr_xor_entry_effect base s pc access.counter
  have payload := access.payload
  have batches := access.iterations
  unfold executeCtrXor ctrXorBody
  generalize ctrXorStart s = start at initialized payload batches ⊢
  have size : input.size = ctrRemaining start := length.trans (congrArg BitVec.toNat initialized.count).symm
  have source : copySource start = s.reg 12#5 := initialized.source
  have target : copyTarget start = s.reg 13#5 := initialized.target
  have encoding (i : Nat) (h : i < input.size) : start.mem.read8 (atByte (copySource start) i) = input[i].toBitVec := by
    rw [source, initialized.memory]
    exact (read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.sourceOutsideSaves i (by rwa [← length])))).trans (encoded i h)
  have progress := ctr_batches_effect base start (ctrBatches start) initialized.pc aligned batches.iteration
  have summary := ctr_loop_exhausted base start initialized.pc aligned batches.iteration
  have processed := ctr_batches_payload base start schedule (ctrBatches start) initialized.pc aligned batches payload
  have correct := ctr_loop_payload_ref base start schedule input initialized.pc aligned size encoding batches payload
  dsimp only at summary correct
  generalize runCtrBatches start (ctrBatches start) = finished at progress summary processed correct
  generalize ctrXorBeforeReturn start = ready at summary ⊢
  let out := Crypto.Poly1305.RISCV64.execute (callerLeave 64) ready
  have guardMem : ready.mem = finished.mem := by
    have memory := congrArg CPU.mem summary.1
    exact memory
  have guardRegs : ready.regs = finished.regs := by
    have registers := congrArg CPU.regs summary.1
    exact registers
  have stack : ready.reg 2#5 = ctrXorStack s := by
    have same : ready.reg 2#5 = finished.reg 2#5 := by unfold Crypto.RISCV64.CPU.reg; rw [guardRegs]
    exact same.trans (progress.stack.trans initialized.stack)
  have range : ctrCompleted start (ctrBatches start) = input.size := by
    unfold ctrCompleted ctrBatches
    rw [Nat.min_eq_left (by omega)]
    exact size.symm
  have stable (p : BitVec 64) (away : OutsideCtrBatch start p) (outside : input.size ≤ (p - s.reg 13#5).toNat) :
      ready.mem.cells p = start.mem.cells p := by
    rw [guardMem]
    exact processed.2 p away (by rwa [range, target])
  have saved (i : Fin 13) : ready.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    have word : ready.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
        (ctrSavedMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [← initialized.memory]
      exact stable _ (ctr_save_outside_batch s start initialized.stack i j) (by rw [length]; exact access.savedOutsideOutput i j)
    exact word.trans (writeWords_word _ _ _ _ i.val i.isLt (by decide))
  have memory : out.mem = ready.mem := caller_return_memory 64 ready
  have popBase : ready.reg 2#5 + 64#64 = savedBase s := by rw [stack, ctr_saved_base]
  change CtrXorLeafResult s out schedule input
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    dsimp only
    have mode : ctrMode start = if s.reg 15#5 = 0#64 then Crypto.Reference.CTRIncrement.full else .low32 := by
      unfold ctrMode
      rw [initialized.mode]
    rw [memory, guardMem, ← target, ← initialized.counter, ← mode]
    exact correct i h
  · rw [show out.reg 2#5 = _ from caller_return_stack 64 ready, stack]
    exact BitVec.sub_add_cancel _ _
  · rw [show out.pc = _ from caller_return_pc 64 ready, popBase]
    have link : ready.mem.read64 (savedBase s + 0#64) = s.reg 1#5 := saved 0
    rw [BitVec.add_zero] at link
    rw [link]
    exact aligned_link _ ret
  · intro i
    rw [show out.reg (frameSlot i.val).register = _ from caller_return_slot 64 ready _ (frameSlot_mem i),
      frameSlotAddress, savedOffset, frameSlot_index, BitVec.ofNat_add, ← BitVec.add_assoc, popBase]
    exact saved i
  · intro p outside stackAway
    have floor : ctrXorStack s = (ctrXorStack s - 432#64) + BitVec.ofNat 64 432 := (BitVec.sub_add_cancel _ _).symm
    have batch : OutsideCtrBatch start p := by
      constructor <;> rw [initialized.stack]
      · rw [floor]
        exact region_store_delta _ _ _ _ _ (by decide) stackAway
      · exact Nat.le_trans (by decide) stackAway
    have noSaves : 104 ≤ (p - savedBase s).toNat := by
      have location : savedBase s = (ctrXorStack s - 432#64) + BitVec.ofNat 64 496 := by
        rw [ctr_saved_base]
        simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [location]
      exact region_store_delta _ _ _ _ _ (by decide) stackAway
    rw [memory, stable p batch outside, initialized.memory]
    exact writeWords_outside _ _ _ _ _ noSaves

end Crypto.AES128CTR.RISCV64
