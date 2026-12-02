import Proofs.AES128CTR.X86CtrWrapperIO
import Proofs.AES128CTR.X86CtrWrapperReturn

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key aes128Expand aes128CtrXor)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.X86_64 (callerStack immediate_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ARM64.Imported (region_store_delta bv_add_sub_add_left address_delta)

def wrapperXorOutput (s : Cpu) : Cpu := executeCtrXor (wrapperReady s) .full
def wrapperSuccessReady (s : Cpu) : Cpu := step wrapperSuccessStatus (wrapperXorOutput s)
def executeCtrSuccess (s : Cpu) : Cpu := wrapperReturn (wrapperSuccessReady s)

structure WrapperSuccessAccess (base : Val) (s : Cpu) (key : AES128Key) : Prop where
  setup : WrapperIOAccess base s
  helper : CtrXorLeafAccess base (wrapperReady s) .full (aes128Expand key)
  returnsFromHelper : canonical (wrapperPC base 0x6a) = true
  sourceOutside : ∀ i < (wrapperInputCount s).toNat,
    OutsideWrapperIO s (atByte (wrapperSource s) i) ∧ 48 ≤ (atByte (wrapperSource s) i - savedBase s).toNat
  counterOutside : ∀ i : Fin 16,
    OutsideWrapperIO s (atByte (s.regs.get .rsi) i.val) ∧ 48 ≤ (atByte (s.regs.get .rsi) i.val - savedBase s).toNat
  savedOutsideOutput : ∀ (i : Fin 7) (j : Fin 8),
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    16 ≤ (p - wrapperHeaderBase s).toNat ∧ (wrapperInputCount s).toNat ≤ (p - wrapperTarget s).toNat
  headerOutsideStack : ∀ j : Fin 16,
    664 ≤ (atByte (wrapperHeaderBase s) j.val - (wrapperStack s - 664#64)).toNat
  capacityOutside : ∀ j : Fin 8,
    let p := atByte (s.regs.get .rcx) j.val
    OutsideWrapperIO s p ∧ 48 ≤ (p - savedBase s).toNat

structure WrapperSuccessResult (s out : Cpu) (key : AES128Key) (input : ByteArray) : Prop where
  payload : ∀ (i : Nat) (hi : i < input.size),
    let expected := aes128CtrXor (aes128Expand key) (readCounter (byteView s.mem) (s.regs.get .rsi)).block input .full
    out.mem.read (atByte (wrapperTarget s) i) = (expected[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec
  capacity : out.mem.readSize .q (s.regs.get .rcx) = wrapperOutputCapacity s
  offset : out.mem.readSize .q (wrapperHeaderBase s) = 24#64
  count : out.mem.readSize .q (s.regs.get .rcx + 16#64) = wrapperInputCount s
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : ∀ p, OutsideWrapperIO s p → 48 ≤ (p - savedBase s).toNat → input.size ≤ (p - wrapperTarget s).toNat →
    out.mem.read p = s.mem.read p
  live : out.ms = none

private theorem helper_stack_inside (s call : Cpu) (place : call.regs.get .rsp = wrapperStack s - 8#64)
    (p : Val) (apart : 664 ≤ (p - (wrapperStack s - 664#64)).toNat) :
    544 ≤ (p - (ctrXorStack call - 424#64)).toNat := by
  have floor : ctrXorStack call - 424#64 = (wrapperStack s - 664#64) + BitVec.ofNat 64 112 := by
    rw [ctrXorStack, callerStack, place]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [floor]
  exact region_store_delta _ _ _ _ _ (by decide) apart

private theorem header_byte_after_output (s : Cpu) (j : Fin 16) (limit : 24 + (wrapperInputCount s).toNat < 2 ^ 64) :
    (wrapperInputCount s).toNat ≤ (atByte (wrapperHeaderBase s) j.val - wrapperTarget s).toNat := by
  have jwidth := j.isLt
  unfold atByte wrapperHeaderBase wrapperTarget
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + j.val < 2 ^ 64)]
  change (wrapperInputCount s).toNat ≤ (2 ^ 64 - 24 + (8 + j.val)) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem capacity_byte_outside_payload (s : Cpu) (j : Fin 8) (limit : 24 + (wrapperInputCount s).toNat < 2 ^ 64) :
    (wrapperInputCount s).toNat ≤ (atByte (s.regs.get .rcx) j.val - wrapperTarget s).toNat := by
  have width := j.isLt
  unfold atByte wrapperTarget
  rw [bv_add_sub_add_left, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
  change (wrapperInputCount s).toNat ≤ (2 ^ 64 - 24 + j.val) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem wrapper_saved_io (s : Cpu) (i : Fin 7) (j : Fin 8)
    (header : 16 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - wrapperHeaderBase s).toNat) :
    OutsideWrapperIO s (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  have iwidth := i.isLt
  have jwidth := j.isLt
  refine ⟨?_, ?_, header⟩
  · rw [wrapper_saved_base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · have savedFloor : savedBase s = (wrapperStack s - 664#64) + BitVec.ofNat 64 1376 := by
      rw [wrapper_saved_base]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [savedFloor, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem wrapper_status_effect (s : Cpu) (live : s.ms = none) :
    step wrapperSuccessStatus s = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} :=
  immediate_effect _ _ _ rfl live

attribute [local irreducible] wrapperReady wrapperExpanded executeCtrXor wrapperReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem wrapper_success_from_called (base : Val) (s expanded called : Cpu) (key : AES128Key) (input : ByteArray)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess base s key) (setup : WrapperReadyEffect base s expanded called key)
    (callAccess : CtrXorLeafAccess base called .full (aes128Expand key)) :
    WrapperSuccessResult s (wrapperReturn (step wrapperSuccessStatus (executeCtrXor called .full))) key input := by
  have readyLength : input.size = (called.regs.get .r8).toNat := length.trans (congrArg BitVec.toNat setup.length).symm
  have outsideRead (p : Val) (apart : OutsideWrapperIO s p) (saved : 48 ≤ (p - savedBase s).toNat) :
      called.mem.read p = s.mem.read p := (setup.frame p apart).trans (encrypt4_pushes_outside s p saved)
  have argument (i : Nat) (hi : i < input.size) : called.mem.read (atByte (called.regs.get .rdx) i) = input[i].toBitVec := by
    rw [setup.source]
    have outside := access.sourceOutside i (by rwa [← length])
    exact (outsideRead _ outside.1 outside.2).trans (encodedInput i hi)
  have counter : readCounter (byteView called.mem) (called.regs.get .rsi) = readCounter (byteView s.mem) (s.regs.get .rsi) := by
    have same (half : Fin 2) : called.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * half.val)) =
        s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * half.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let byte : Fin 16 := ⟨8 * half.val + j, by have := half.isLt; omega⟩
      exact outsideRead _ (access.counterOutside byte).1 (access.counterOutside byte).2
    have first : called.mem.readSize .q (s.regs.get .rsi) = s.mem.readSize .q (s.regs.get .rsi) := by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] using same 0
    rw [setup.counter, readCounter, readCounter, ← byteView_read64, ← byteView_read64, ← byteView_read64, ← byteView_read64,
      first, show called.mem.readSize .q (s.regs.get .rsi + 8#64) = _ from same 1]
    rfl
  have helper := ctr_xor_leaf_effect base called .full (aes128Expand key) input setup.live setup.pc
    (by rw [setup.link]; exact access.returnsFromHelper) setup.mode readyLength argument callAccess
  dsimp only at helper
  generalize executeCtrXor called .full = encrypted at helper ⊢
  obtain ⟨outputs, stack, _, running, _, effect⟩ := helper
  have afterSP : encrypted.regs.get .rsp = wrapperStack s := by rw [stack, setup.stack, BitVec.sub_add_cancel]
  have same (p : Val) (floor : 664 ≤ (p - (wrapperStack s - 664#64)).toNat) (outside : input.size ≤ (p - wrapperTarget s).toNat) :
      encrypted.mem.read p = called.mem.read p := effect p (by rw [setup.target]; exact outside) (helper_stack_inside s called setup.stack p floor)
  let ready := step wrapperSuccessStatus encrypted
  have readyEq : ready = _ := wrapper_status_effect encrypted running
  have atReturn : ready.regs.get .rsp = wrapperStack s := by
    rw [readyEq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp), afterSP]
  have mem : ready.mem = encrypted.mem := by
    have equality := congrArg Cpu.mem readyEq
    exact equality
  have saved (i : Fin 7) (j : Fin 8) :
      let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ready.mem.read p = (pushedMemory s 6).read p := by
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    obtain ⟨header, away⟩ := access.savedOutsideOutput i j
    have outside := wrapper_saved_io s i j header
    change ready.mem.read p = _
    rw [mem, same p outside.work (by rw [length]; exact away)]
    exact setup.frame p outside
  have returned := wrapper_return_effect s ready ((congrArg Cpu.ms readyEq).trans running) atReturn link saved
  have resultMem : (wrapperReturn ready).mem = encrypted.mem := returned.memory.trans mem
  have keptHeader (j : Fin 16) : encrypted.mem.read (atByte (wrapperHeaderBase s) j.val) =
      called.mem.read (atByte (wrapperHeaderBase s) j.val) := by
    apply same _ (access.headerOutsideStack j)
    rw [length]
    exact header_byte_after_output s j (lt_of_le_of_lt room (wrapperOutputCapacity s).isLt)
  refine ⟨?_, ?_, ?_, ?_, ?_, returned.stack, returned.link, returned.registers, ?_, returned.live⟩
  · intro i hi
    rw [resultMem, ← setup.target]
    have byte := outputs i hi
    rw [counter] at byte
    exact byte
  · rw [resultMem, wrapperOutputCapacity]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    let byte : Fin 8 := ⟨j, hj⟩
    obtain ⟨apart, savedFrame⟩ := access.capacityOutside byte
    have outside := capacity_byte_outside_payload s byte (lt_of_le_of_lt room (wrapperOutputCapacity s).isLt)
    exact (same _ apart.work (by rwa [length])).trans (outsideRead _ apart savedFrame)
  · have keeps (i : Fin 8) : encrypted.mem.read (wrapperHeaderBase s + BitVec.ofNat 64 i.val) =
        called.mem.read (wrapperHeaderBase s + BitVec.ofNat 64 i.val) :=
      keptHeader ⟨i.val, by have := i.isLt; omega⟩
    have word : encrypted.mem.readSize .q (wrapperHeaderBase s) = called.mem.readSize .q (wrapperHeaderBase s) :=
      Mem.readN_congr _ _ _ 8 (fun j hj => keeps ⟨j,hj⟩)
    rw [resultMem, word]
    have p : s.regs.get .rcx + 16#64 = wrapperHeaderBase s + 8#64 := by unfold wrapperHeaderBase; rw [BitVec.add_assoc]; rfl
    let header := expanded.mem.writeSize .q (wrapperHeaderBase s) 24#64
    have stable : called.mem.readSize .q (wrapperHeaderBase s) = header.readSize .q (wrapperHeaderBase s) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hi
      have slot : 8 ≤ (wrapperHeaderBase s + BitVec.ofNat 64 j - (wrapperStack s - 8#64)).toNat :=
        wrapper_call_slot s _ (access.headerOutsideStack ⟨j, by omega⟩)
      have after : 8 ≤ (wrapperHeaderBase s + BitVec.ofNat 64 j - (s.regs.get .rcx + 16#64)).toNat := by
        rw [p, bv_add_sub_add_left, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        change 8 ≤ ((2 ^ 64 - 8) + j) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [setup.outputHeader]
      exact (store64_outside _ _ _ _ slot).trans (store64_outside _ _ _ _ after)
    exact stable.trans (readSize_writeSize_q _ _ _)
  · have place (j : Fin 8) : s.regs.get .rcx + 16#64 + BitVec.ofNat 64 j.val =
        atByte (wrapperHeaderBase s) (8 + j.val) := by
      unfold atByte wrapperHeaderBase
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (s.regs.get .rcx) 8#64 8#64]
      rfl
    have sameHeader (j : Fin 8) : encrypted.mem.read (s.regs.get .rcx + 16#64 + BitVec.ofNat 64 j.val) =
        called.mem.read (s.regs.get .rcx + 16#64 + BitVec.ofNat 64 j.val) := by
      rw [place]
      exact keptHeader ⟨8 + j.val, by have := j.isLt; omega⟩
    have word : encrypted.mem.readSize .q (s.regs.get .rcx + 16#64) = called.mem.readSize .q (s.regs.get .rcx + 16#64) :=
      Mem.readN_congr _ _ _ 8 (fun j hj => sameHeader ⟨j,hj⟩)
    let header := (expanded.mem.writeSize .q (wrapperHeaderBase s) 24#64).writeSize .q (s.regs.get .rcx + 16#64)
      (wrapperInputCount s)
    have stable : called.mem.readSize .q (s.regs.get .rcx + 16#64) = header.readSize .q (s.regs.get .rcx + 16#64) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hi
      rw [setup.outputHeader]
      apply store64_outside
      rw [place ⟨j,hi⟩]
      exact wrapper_call_slot s _ (access.headerOutsideStack ⟨8 + j, by omega⟩)
    rw [resultMem, word, stable]
    exact readSize_writeSize_q _ _ _
  · rw [returned.status, readyEq, Regs.get_set_same]
  · intro p apart savedFrame outside
    rw [resultMem, same p apart.work outside]
    exact outsideRead p apart savedFrame

set_option maxRecDepth 8192 in
theorem wrapper_success_effect (base : Val) (s : Cpu) (key : AES128Key) (input : ByteArray)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (hi : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess base s key) : WrapperSuccessResult s (executeCtrSuccess s) key input := by
  have setup := wrapper_ready_effect base s key live pc room access.setup encodedKey
  exact wrapper_success_from_called base s (wrapperExpanded s) (wrapperReady s) key input link room length
    encodedInput access setup access.helper

end Crypto.AES128CTR.X86_64
