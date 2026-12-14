import Proofs.AES128CTR.RISCV64EncryptPrepare

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index aligned_link)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase frameSlotAddress savedOffset caller_enter_execution caller_enter_saved
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (region_store_delta bv_add_sub_add_left)

def encrypt4Rounds (s : CPU) : CPU := runEncryptRounds (encrypt4AtRounds s) 10
def encrypt4Inverse (s : CPU) : CPU := executeBitslice (encryptInverseEntry (encrypt4Rounds s))
def executeEncrypt4 (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute (callerLeave 0) (encrypt4Inverse s)

structure Encrypt4Access (s : CPU) : Prop where
  prepare : Encrypt4PrepareAccess s
  round : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds (encrypt4AtRounds s) r.val) r
  inverse : BitsliceLeafSeparation (encryptInverseEntry (encrypt4Rounds s))
  inverseDirection : let ready := encryptInverseEntry (encrypt4Rounds s)
    ready.mem.read64 (ready.reg 11#5) = 1#64
  savedOutsideData : ∀ (i : Fin 13) (j : Fin 8),
    64 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - encrypt4Buffer s).toNat

attribute [local irreducible] encrypt4AtRounds runEncryptRounds executeBitslice encryptInverseEntry

set_option maxRecDepth 8192 in
private theorem encrypt4_rounds_from_prepare (base : BitVec 64) (s started : CPU)
    (aligned : base.toNat % 2 = 0)
    (initial : readPlanesAt started (encrypt4Buffer s) =
      xorPlanes (bitslice (readPlanesAt s (encrypt4Buffer s))) (encrypt4Keys s 0))
    (schedule : readSchedule started = encrypt4Keys s) (key : encryptScheduleRegister started = s.reg 10#5)
    (buffer : encryptDataRegister started = encrypt4Buffer s) (stack : started.reg 2#5 = savedBase s)
    (count : encryptRoundRegister started = 1#64) (cursor : started.pc = encryptPC base 0x54)
    (prepFrame : ∀ p, OutsideEncrypt4Work s p → started.mem.cells p = (encryptSavedMemory s).cells p)
    (access : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds started r.val) r)
    (apart : ∀ (r : Fin 11) (i j : Fin 8),
      OutsideEncrypt4Work s (mixLaneAddress (s.reg 10#5 + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val)) :
    let out := runEncryptRounds started 10
    readPlanesAt out (encrypt4Buffer s) = encryptPlanes (encrypt4Keys s) (bitslice (readPlanesAt s (encrypt4Buffer s))) ∧
    encryptDataRegister out = encrypt4Buffer s ∧ out.reg 2#5 = savedBase s ∧ out.pc = encryptPC base 0x76 ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.cells p = (encryptSavedMemory s).cells p) := by
  have keyOutside : EncryptScheduleOutside started := by
    intro r i j
    unfold scheduleAddress
    rw [key]
    have away := apart r i j
    exact ⟨by rw [buffer]; exact away.buffer, by rw [stack]; exact away.stack⟩
  have checked := encrypt_rounds_effect base started count cursor aligned access keyOutside 10 (by decide)
  dsimp only at checked ⊢
  generalize shape : runEncryptRounds started 10 = rounds at checked ⊢
  obtain ⟨value, _, outBuffer, _, outStack, next, frame⟩ := checked
  refine ⟨?_, outBuffer.trans buffer, outStack.trans stack, next, ?_⟩
  · have data : readPlanesAt started (encryptDataRegister started) =
        xorPlanes (bitslice (readPlanesAt s (encrypt4Buffer s))) (encrypt4Keys s 0) :=
      (congrArg (readPlanesAt started) buffer).trans initial
    have combined := congrArg₂ (fun keys planes => encryptRoundPrefix keys planes 10) schedule data
    exact (congrArg (readPlanesAt rounds) buffer.symm).trans
      (value.trans (combined.trans (round_prefix_encrypt (encrypt4Keys s) (bitslice (readPlanesAt s (encrypt4Buffer s))))))
  · intro p away
    have geometry : OutsideRound started p := ⟨by rw [buffer]; exact away.buffer, by rw [stack]; exact away.stack⟩
    exact (frame p geometry).trans (prepFrame p away)

private theorem encrypt4_inverse_from_rounds (base : BitVec 64) (s rounds : CPU) (aligned : base.toNat % 2 = 0)
    (value : readPlanesAt rounds (encrypt4Buffer s) = encryptPlanes (encrypt4Keys s) (bitslice (readPlanesAt s (encrypt4Buffer s))))
    (data : encryptDataRegister rounds = encrypt4Buffer s) (stack : rounds.reg 2#5 = savedBase s)
    (pc : rounds.pc = encryptPC base 0x76)
    (frame : ∀ p, OutsideEncrypt4Work s p → rounds.mem.cells p = (encryptSavedMemory s).cells p)
    (access : BitsliceLeafSeparation (encryptInverseEntry rounds))
    (direction : let ready := encryptInverseEntry rounds
      ready.mem.read64 (ready.reg 11#5) = 1#64) :
    let out := executeBitslice (encryptInverseEntry rounds)
    readPlanesAt out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (readPlanesAt s (encrypt4Buffer s)) ∧
    out.reg 2#5 = savedBase s ∧ out.pc = encryptPC base 0x84 ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.cells p = (encryptSavedMemory s).cells p) := by
  have call := encrypt_inverse_call_effect base rounds pc
  obtain ⟨output, outSP, _, _, cursor, outside⟩ :=
    encrypt_bitslice_call_effect rounds (encryptInverseEntry rounds) (rounds.reg 18#5) (rounds.reg 9#5)
      (encryptPC base 0x84) (base + BitVec.ofNat 64 bitsliceOffset) true call direction access
      (encrypt_return_even base 0x84 aligned (by decide))
  have ptr : rounds.reg 18#5 = encrypt4Buffer s := data
  refine ⟨?_, outSP.trans stack, cursor, ?_⟩
  · rw [ptr] at output
    rw [output, value, encryptWords]
    rfl
  · intro p away
    have outsideData : 64 ≤ (p - rounds.reg 18#5).toNat := by rw [ptr]; exact away.buffer
    have outsideStack : 16 ≤ (p - leafStack rounds).toNat := by
      rw [leafStack, stack]
      exact nested_transpose_distance _ _ away.stack
    exact (outside p outsideData outsideStack).trans (frame p away)

theorem encrypt4_body_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4Access s) :
    let out := encrypt4Inverse s
    readPlanesAt out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (readPlanesAt s (encrypt4Buffer s)) ∧
    out.reg 2#5 = savedBase s ∧ out.pc = encryptPC base 0x84 ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.cells p = (encryptSavedMemory s).cells p) := by
  obtain ⟨input, schedule, key, data, stack, index, next, frame⟩ := encrypt4_prepare_effect base s pc aligned access.prepare
  obtain ⟨output, buffer, outSP, cursor, outside⟩ := encrypt4_rounds_from_prepare base s (encrypt4AtRounds s) aligned
    input schedule key data stack index next frame access.round (fun r i j => (access.prepare.scheduleOutside r i j).1)
  exact encrypt4_inverse_from_rounds base s (encrypt4Rounds s) aligned output buffer outSP cursor outside access.inverse access.inverseDirection

private theorem saved_byte_in_caller (s : CPU) (i : Fin 13) (j : Fin 8) :
    320 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (savedBase s - 320#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.sub_eq_add_neg (savedBase s) 320#64, bv_add_sub_add_left,
    BitVec.sub_eq_add_neg, BitVec.neg_neg, ← show BitVec.ofNat 64 320 = 320#64 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · omega
  · have := i.isLt; have := j.isLt; omega

set_option maxRecDepth 8192 in
theorem encrypt4_leaf_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (ret : (s.reg 1#5).toNat % 2 = 0) (access : Encrypt4Access s) :
    let out := executeEncrypt4 s
    readPlanesAt out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (readPlanesAt s (encrypt4Buffer s)) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
    (∀ p, 64 ≤ (p - encrypt4Buffer s).toNat → 432 ≤ (p - (savedBase s - 320#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  let inverse := encrypt4Inverse s
  let out := executeEncrypt4 s
  obtain ⟨value, stack, _, frame⟩ := encrypt4_body_effect base s pc aligned access
  have memory : out.mem = inverse.mem := caller_return_memory 0 inverse
  have restored (i : Fin 13) :
      inverse.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    have read : inverse.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
        (encryptSavedMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      exact frame _ ⟨access.savedOutsideData i j, saved_byte_in_caller s i j⟩
    exact read.trans (writeWords_word _ _ _ _ i.val i.isLt (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold readPlanesAt
    rw [memory]
    exact value
  · rw [show out.pc = _ from caller_return_pc 0 inverse, stack]
    have orig := restored 0
    change inverse.mem.read64 (savedBase s + 0#64) = s.reg 1#5 at orig
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, orig]
    exact aligned_link _ ret
  · rw [show out.reg 2#5 = _ from caller_return_stack 0 inverse, stack, savedBase, BitVec.sub_add_cancel]
  · intro i
    have member : ∀ i : Fin 13, frameSlot i.val ∈ frameSlots := by decide +kernel
    rw [show out.reg (frameSlot i.val).register = _ from caller_return_slot 0 inverse _ (member i)]
    rw [frameSlotAddress, savedOffset, Nat.zero_add, frameSlot_index, stack]
    exact restored i
  · intro p dataAway stackAway
    have outer : savedBase s = (savedBase s - 320#64) + BitVec.ofNat 64 320 := (BitVec.sub_add_cancel _ _).symm
    have noSaved : 104 ≤ (p - savedBase s).toNat := by
      rw [outer]
      exact region_store_delta _ _ _ _ _ (by decide) stackAway
    rw [memory]
    exact (frame p ⟨dataAway, Nat.le_trans (by decide) stackAway⟩).trans (encrypt_saved_outside s p noSaved)

end Crypto.AES128CTR.RISCV64
