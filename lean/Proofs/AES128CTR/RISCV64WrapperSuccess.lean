import Proofs.AES128CTR.RISCV64WrapperIO
import Proofs.AES128CTR.RISCV64WrapperReturn

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key aes128Expand aes128CtrXor)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (region_store_delta address_delta read8_of_cell)

def wrapperXorOutput (s : CPU) : CPU := executeCtrXor (wrapperReady s)
def wrapperSuccessReady (s : CPU) : CPU := wrapperSuccessStatus.step (wrapperXorOutput s)
def executeCtrSuccess (s : CPU) : CPU := wrapperReturn (wrapperSuccessReady s)

structure WrapperSuccessAccess (s : CPU) (key : AES128Key) : Prop where
  setup : WrapperIOAccess s
  helper : CtrXorLeafAccess (wrapperReady s) (aes128Expand key)
  sourceOutside : ∀ i < (wrapperInputCount s).toNat,
    OutsideWrapperIO s (atByte (wrapperSource s) i) ∧ 104 ≤ (atByte (wrapperSource s) i - savedBase s).toNat
  counterOutside : ∀ i : Fin 16,
    OutsideWrapperIO s (atByte (s.reg 11#5) i.val) ∧ 104 ≤ (atByte (s.reg 11#5) i.val - savedBase s).toNat
  savedOutsideOutput : ∀ (i : Fin 13) (j : Fin 8),
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    16 ≤ (p - wrapperHeaderBase s).toNat ∧ (wrapperInputCount s).toNat ≤ (p - wrapperTarget s).toNat
  headerOutsideStack : ∀ j : Fin 24, 672 ≤ (atByte (s.reg 13#5) j.val - (wrapperStack s - 672#64)).toNat
  capacityOutsideFrame : ∀ j : Fin 8, 816 ≤ (atByte (s.reg 13#5) j.val - wrapperStack s).toNat

structure WrapperSuccessResult (s out : CPU) (key : AES128Key) (input : ByteArray) : Prop where
  payload : ∀ (i : Nat) (hi : i < input.size),
    let expected := aes128CtrXor (aes128Expand key) (readCounter s.mem (s.reg 11#5)).block input .full
    out.mem.read8 (atByte (wrapperTarget s) i) = (expected[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec
  capacity : out.mem.read64 (s.reg 13#5) = wrapperOutputCapacity s
  offset : out.mem.read64 (wrapperHeaderBase s) = 24#64
  count : out.mem.read64 (s.reg 13#5 + 16#64) = wrapperInputCount s
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = s.reg 2#5
  link : out.pc = s.reg 1#5
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : ∀ p, OutsideWrapperIO s p → 104 ≤ (p - savedBase s).toNat → input.size ≤ (p - wrapperTarget s).toNat →
    out.mem.cells p = s.mem.cells p

private theorem helper_stack_inside (s call : CPU) (stack : call.reg 2#5 = wrapperStack s)
    (p : BitVec 64) (apart : 672 ≤ (p - (wrapperStack s - 672#64)).toNat) :
    608 ≤ (p - (ctrXorStack call - 432#64)).toNat := by
  have floor : ctrXorStack call - 432#64 = (wrapperStack s - 672#64) + BitVec.ofNat 64 64 := by
    rw [ctrXorStack, reservedStack, stack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [floor]
  exact region_store_delta _ _ _ _ _ (by decide) apart

private theorem byte_before_region (p : BitVec 64) (j start n : Nat) (before : j < start) (fits : start + n < 2 ^ 64) :
    n ≤ (atByte p j - atByte p start).toNat := by
  rw [atByte, atByte, Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : start < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem wrapper_saved_io (s : CPU) (i : Fin 13) (j : Fin 8)
    (header : 16 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - wrapperHeaderBase s).toNat) :
    OutsideWrapperIO s (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨?_, ?_, header⟩
  · rw [wrapper_saved_base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · have floor : savedBase s = (wrapperStack s - 672#64) + BitVec.ofNat 64 1376 := by
      rw [wrapper_saved_base]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [floor, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

attribute [local irreducible] wrapperReady wrapperExpanded executeCtrXor wrapperReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem wrapper_success_from_called (base : BitVec 64) (s expanded called : CPU)
    (key : AES128Key) (input : ByteArray) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess s key) (setup : WrapperReadyEffect base s expanded called key)
    (callAccess : CtrXorLeafAccess called (aes128Expand key)) :
    WrapperSuccessResult s (wrapperReturn (wrapperSuccessStatus.step (executeCtrXor called))) key input := by
  have readyLength : input.size = (called.reg 14#5).toNat := length.trans (congrArg BitVec.toNat setup.count).symm
  have outsideRead (p : BitVec 64) (apart : OutsideWrapperIO s p) (saved : 104 ≤ (p - savedBase s).toNat) :
      called.mem.cells p = s.mem.cells p := (setup.frame p apart).trans (writeWords_outside _ _ _ _ _ saved)
  have argument (i : Nat) (hi : i < input.size) : called.mem.read8 (atByte (called.reg 12#5) i) = input[i].toBitVec := by
    rw [setup.source]
    obtain ⟨outside, frame⟩ := access.sourceOutside i (by rwa [← length])
    exact (read8_of_cell _ (outsideRead _ outside frame)).trans (encodedInput i hi)
  have counter : readCounter called.mem (called.reg 11#5) = readCounter s.mem (s.reg 11#5) := by
    have word (half : Fin 2) : called.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * half.val)) =
        s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * half.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let byte : Fin 16 := ⟨8 * half.val + j.val, by have := half.isLt; have := j.isLt; omega⟩
      exact outsideRead _ (access.counterOutside byte).1 (access.counterOutside byte).2
    have first : called.mem.read64 (s.reg 11#5) = s.mem.read64 (s.reg 11#5) := by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] using word 0
    rw [setup.counter, readCounter, readCounter, first, show called.mem.read64 (s.reg 11#5 + 8#64) = _ from word 1]
    rfl
  have back : (called.reg 1#5).toNat % 2 = 0 := by rw [setup.link]; exact wrapper_pc_even base _ aligned (by decide)
  have helper := ctr_xor_leaf_effect base called (aes128Expand key) input setup.pc aligned back readyLength argument callAccess
  generalize executeCtrXor called = encrypted at helper ⊢
  have same (p : BitVec 64) (floor : 672 ≤ (p - (wrapperStack s - 672#64)).toNat)
      (outside : input.size ≤ (p - wrapperTarget s).toNat) : encrypted.mem.cells p = called.mem.cells p :=
    helper.memory p (by rwa [setup.target]) (helper_stack_inside s called setup.stack p floor)
  let ready := wrapperSuccessStatus.step encrypted
  have readyEq : ready = _ := wrapper_status_effect encrypted
  have atReturn : ready.reg 2#5 = wrapperStack s := by
    rw [readyEq, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, helper.stack, setup.stack]
    rfl
  have mem : ready.mem = encrypted.mem := by
    rw [readyEq, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  have saved (i : Fin 13) (j : Fin 8) :
      let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ready.mem.cells p = (wrapperSavedMemory s).cells p := by
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    obtain ⟨header, away⟩ := access.savedOutsideOutput i j
    have outside := wrapper_saved_io s i j header
    change ready.mem.cells p = _
    rw [mem, same p outside.work (by rwa [length])]
    exact setup.frame p outside
  have returned := wrapper_return_effect s ready atReturn link saved
  have resultMem : (wrapperReturn ready).mem = encrypted.mem := returned.memory.trans mem
  have keptHeader (j : Fin 24) : encrypted.mem.cells (atByte (s.reg 13#5) j.val) =
      called.mem.cells (atByte (s.reg 13#5) j.val) := by
    apply same _ (access.headerOutsideStack j)
    rw [length]
    exact byte_before_region _ _ 24 _ j.isLt (lt_of_le_of_lt room (wrapperOutputCapacity s).isLt)
  have outputWord (i : Fin 2) : encrypted.mem.read64 (wrapperHeaderBase s + BitVec.ofNat 64 (8 * i.val)) =
      if i.val = 0 then 24#64 else wrapperInputCount s := by
    have sameWord : encrypted.mem.read64 (wrapperHeaderBase s + BitVec.ofNat 64 (8 * i.val)) =
        called.mem.read64 (wrapperHeaderBase s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      let k : Fin 24 := ⟨8 + (8 * i.val + j.val), by have := i.isLt; have := j.isLt; omega⟩
      unfold wrapperHeaderBase
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact keptHeader k
    rw [sameWord, setup.memory, writeWrapperHeader]
    exact writeWords_word _ _ _ _ i.val i.isLt (by decide)
  change WrapperSuccessResult s (wrapperReturn ready) key input
  refine ⟨?_, ?_, ?_, ?_, ?_, returned.stack, returned.link, returned.registers, ?_⟩
  · intro i hi
    rw [resultMem, ← setup.target]
    have byte := helper.payload i hi
    dsimp only at byte
    rw [counter, setup.mode, if_pos rfl] at byte
    exact byte
  · rw [resultMem, wrapperOutputCapacity]
    apply read64_eq_of_cells
    intro j
    let byte : Fin 24 := ⟨j.val, by have := j.isLt; omega⟩
    have away : OutsideWrapperIO s (atByte (s.reg 13#5) j.val) :=
      ⟨Nat.le_trans (by decide) (access.capacityOutsideFrame j), access.headerOutsideStack byte,
        byte_before_region _ _ 8 16 j.isLt (by decide)⟩
    have saved : 104 ≤ (atByte (s.reg 13#5) j.val - savedBase s).toNat := by
      rw [wrapper_saved_base]
      exact region_store_delta _ _ _ _ _ (by decide) (access.capacityOutsideFrame j)
    exact (keptHeader byte).trans (outsideRead _ away saved)
  · rw [resultMem]
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero, if_pos rfl] using outputWord 0
  · rw [resultMem]
    have next := outputWord 1
    change encrypted.mem.read64 (wrapperHeaderBase s + 8#64) = wrapperInputCount s at next
    rw [wrapperHeaderBase, BitVec.add_assoc] at next
    exact next
  · rw [returned.status, readyEq, Crypto.RISCV64.reg_put]
    rfl
  · intro p apart savedFrame outside
    rw [resultMem, same p apart.work outside]
    exact outsideRead p apart savedFrame

set_option maxRecDepth 8192 in
theorem wrapper_success_effect (base : BitVec 64) (s : CPU) (key : AES128Key) (input : ByteArray)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess s key) :
    WrapperSuccessResult s (executeCtrSuccess s) key input := by
  have setup := wrapper_ready_effect base s key pc aligned room access.setup encodedKey
  exact wrapper_success_from_called base s (wrapperExpanded s) (wrapperReady s) key input aligned link room length
    encodedInput access setup access.helper

end Crypto.AES128CTR.RISCV64
