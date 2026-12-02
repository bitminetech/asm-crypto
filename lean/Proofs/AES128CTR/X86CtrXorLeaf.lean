import Proofs.AES128CTR.X86CtrPayload

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (CTRIncrement AES128Schedule aes128CtrXor)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerStack caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase savedOffset frame_saved_memory frame_saved_word
  restored_register restored_live restored_stack_and_link store64_outside)
open Crypto.X86_64 (savedReg byteView byteView_read)
open Crypto.ARM64.Imported (region_store_delta address_delta read8_of_cell)

def ctrXorBody (s : Cpu) (mode : CTRIncrement) : Cpu := ctrXorBeforeReturn (ctrXorStart s) mode
def executeCtrXor (s : Cpu) (mode : CTRIncrement) : Cpu := execute (returnCode 72#64 4) (ctrXorBody s mode)

structure CtrXorLeafAccess (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) : Prop where
  counter : CtrCounterRead s
  payload : CtrPayloadSeparation (ctrXorStart s)
  iterations : CtrBatchesAccess base (ctrXorStart s) mode schedule (ctrBatches (ctrXorStart s))
  exit : canonical (ctrXorPC base 0xd9) = true
  sourceOutsideSaves : ∀ i < (s.regs.get .r8).toNat, 120 ≤ (atByte (s.regs.get .rdx) i - ctrXorStack s).toNat
  savedOutsideOutput : ∀ (i : Fin 7) (j : Fin 8), (s.regs.get .r8).toNat ≤
    (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.regs.get .rcx).toNat

private theorem ctr_saved_base (s : Cpu) : savedBase s = ctrXorStack s + 72#64 := by
  rw [ctrXorStack, callerStack, BitVec.sub_add_cancel]
  rfl

private theorem ctr_xor_entry_frame (s : Cpu) (m : Mem) (shape : m = (pushedMemory s 6).writeSize .q
    (ctrXorStack s + 64#64) (s.regs.get .r9)) (p : Val) (away : 120 ≤ (p - ctrXorStack s).toNat) : m.read p = s.mem.read p := by
  have marker : 8 ≤ (p - (ctrXorStack s + 64#64)).toNat := region_store_delta _ _ _ _ _ (by decide) away
  have saved : 48 ≤ (p - savedBase s).toNat := by
    rw [ctr_saved_base]
    exact region_store_delta _ _ _ _ _ (by decide) away
  rw [shape, store64_outside _ _ _ _ marker]
  exact encrypt4_pushes_outside s p saved

private theorem ctr_save_outside_batch (s : Cpu) (i : Fin 7) (j : Fin 8) (opened : Cpu)
    (stack : opened.regs.get .rsp = ctrXorStack s) :
    OutsideCtrBatch opened (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  have ki := i.isLt
  have kj := j.isLt
  constructor
  · rw [stack, ctr_saved_base, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (ctrXorStack s),
      BitVec.add_sub_cancel, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 72 + (8 * i.val + j.val) < 2 ^ 64)]
    omega
  · have base : ctrXorStack s + 72#64 = (ctrXorStack s - 424#64) + BitVec.ofNat 64 496 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [stack, ctr_saved_base, base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 496 + (8 * i.val + j.val) < 2 ^ 64)]
    omega

private theorem ctr_saved_slot_mode (s : Cpu) (i : Fin 7) (j : Fin 8) :
    8 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (ctrXorStack s + 64#64)).toNat := by
  have idx := i.isLt
  have byte := j.isLt
  rw [ctr_saved_base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub]
  simp only [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 72 + (8 * i.val + j.val) < 2 ^ 64)]
  change 8 ≤ (2 ^ 64 - 64 + (72 + (8 * i.val + j.val))) % 2 ^ 64
  rw [show 2 ^ 64 - 64 + (72 + (8 * i.val + j.val)) = 2 ^ 64 + (8 + (8 * i.val + j.val)) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

attribute [local irreducible] execute ctrXorStart ctrXorBeforeReturn runCtrBatches

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem ctr_xor_leaf_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) (input : ByteArray)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (modeArg : s.regs.get .r9 = ctrModeWord mode) (length : input.size = (s.regs.get .r8).toNat)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read (atByte (s.regs.get .rdx) i) = input[i].toBitVec)
    (access : CtrXorLeafAccess base s mode schedule) :
    let out := executeCtrXor s mode
    let expected := aes128CtrXor schedule (readCounter (byteView s.mem) (s.regs.get .rsi)).block input mode
    (∀ (i : Nat) (h : i < input.size), out.mem.read (atByte (s.regs.get .rcx) i) =
        (expected[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (∀ p, input.size ≤ (p - s.regs.get .rcx).toNat → 544 ≤ (p - (ctrXorStack s - 424#64)).toNat →
      out.mem.read p = s.mem.read p) := by
  have initialized := ctr_xor_entry_effect base s live pc access.counter
  have payload := access.payload
  have batches := access.iterations
  unfold executeCtrXor ctrXorBody
  dsimp only
  generalize ctrXorStart s = start at initialized payload batches ⊢
  have marker := initialized.mode.trans modeArg
  have size : input.size = ctrRemaining start := length.trans (congrArg BitVec.toNat initialized.count).symm
  have source : copySource start = s.regs.get .rdx := initialized.source
  have target : copyTarget start = s.regs.get .rcx := initialized.target
  have encoding (i : Nat) (h : i < input.size) : start.mem.read (atByte (copySource start) i) = input[i].toBitVec := by
    rw [source, ctr_xor_entry_frame s start.mem initialized.memory _ (access.sourceOutsideSaves i (by simpa only [length] using h))]
    exact encoded i h
  have progress := ctr_batches_effect base start mode (ctrBatches start) initialized.live initialized.pc marker batches.iteration
  have summary := ctr_loop_exhausted base start mode initialized.live initialized.pc marker batches.iteration access.exit
  have abstract := ctr_batches_payload base start mode schedule (ctrBatches start) initialized.live initialized.pc marker batches payload
  have correct := ctr_loop_payload_ref base start mode schedule input initialized.live initialized.pc marker size encoding batches payload
  dsimp only at summary correct
  generalize runCtrBatches start mode (ctrBatches start) = finished at progress summary abstract correct
  generalize ctrXorBeforeReturn start mode = restored at summary ⊢
  obtain ⟨guardRegs, guardMem, _, guardLive, _⟩ := summary
  have rng : ctrCompleted start (ctrBatches start) = input.size := by
    unfold ctrCompleted ctrBatches
    rw [Nat.min_eq_left (by omega)]
    exact size.symm
  have stable (p : Val) (away : OutsideCtrBatch start p) (separate : input.size ≤ (p - s.regs.get .rcx).toNat) :
      restored.mem.read p = start.mem.read p := by
    rw [guardMem, ← byteView_read, ← byteView_read]
    exact read8_of_cell _ (abstract.2 p away (by rwa [rng, target]))
  have saved (i : Fin 7) : restored.mem.readSize .q (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j inside
    let b : Fin 8 := ⟨j, inside⟩
    have location := ctr_save_outside_batch s i b start initialized.stack
    have apart : input.size ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j - s.regs.get .rcx).toNat := by
      rw [length]
      exact access.savedOutsideOutput i b
    have other := stable _ location apart
    rw [other, initialized.memory]
    exact store64_outside _ _ _ _ (ctr_saved_slot_mode s i b)
  have linkAddress : savedBase s + 48#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  have link : restored.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [← linkAddress, show restored.mem.readSize .q (savedBase s + 48#64) = _ from saved 6]
    apply Mem.readN_congr _ _ _ 8
    intro j inside
    apply encrypt4_pushes_outside
    change 48 ≤ (savedBase s + BitVec.ofNat 64 48 + BitVec.ofNat 64 j - savedBase s).toNat
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)]
    omega
  have stack : restored.regs.get .rsp = ctrXorStack s := by
    rw [guardRegs]
    exact progress.stack.trans initialized.stack
  have popBase : restored.regs.get .rsp + 72#64 = savedBase s := by rw [stack, ctr_saved_base]
  have returnAt : restored.regs.get .rsp + 72#64 + 48#64 = s.regs.get .rsp := by rw [popBase, linkAddress]
  have valid : canonical (restored.mem.readSize .q (restored.regs.get .rsp + 72#64 + 48#64)) = true := by rwa [returnAt, link]
  rw [caller_leave_execution restored 72#64 4 guardLive valid]
  obtain ⟨retSP, retPC, mem⟩ := restored_stack_and_link restored 72#64 4
  refine ⟨?_, ?_, ?_, (restored_live restored 72#64 4).trans guardLive, ?_, ?_⟩
  · intro i h
    rw [mem, guardMem, ← target, ← initialized.counter]
    exact correct i h
  · rw [retSP, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, returnAt]
  · rw [retPC, returnAt, link]
  · intro i
    rw [restored_register, popBase]
    let slot : Fin 7 := ⟨5 - i.val, by omega⟩
    have checked := saved slot
    change restored.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _ at checked
    change restored.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    rw [checked, ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  · intro p outside stackAway
    have work : OutsideCtrBatch start p := by
      constructor <;> rw [initialized.stack]
      · have begin : ctrXorStack s = (ctrXorStack s - 424#64) + BitVec.ofNat 64 424 := (BitVec.sub_add_cancel _ _).symm
        rw [begin]
        exact region_store_delta _ _ _ _ _ (by decide) stackAway
      · exact Nat.le_trans (by decide) stackAway
    have entry : 120 ≤ (p - ctrXorStack s).toNat := by
      have begin : ctrXorStack s = (ctrXorStack s - 424#64) + BitVec.ofNat 64 424 := (BitVec.sub_add_cancel _ _).symm
      rw [begin]
      exact region_store_delta _ _ _ _ _ (by decide) stackAway
    rw [mem]
    exact (stable p work outside).trans (ctr_xor_entry_frame s start.mem initialized.memory p entry)

end Crypto.AES128CTR.X86_64
