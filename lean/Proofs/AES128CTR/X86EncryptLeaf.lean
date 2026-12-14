import Proofs.AES128CTR.X86EncryptPrepare

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase savedOffset frame_saved_memory
  frame_saved_word restoredState restored_stack_and_link restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
open Crypto.ARM64.Imported (region_store_delta address_delta)

def encrypt4Rounds (s : Cpu) : Cpu := runEncryptRounds (encrypt4AtRounds s) 10
def encrypt4Inverse (s : Cpu) : Cpu := executeBitslice (encryptInverseEntry (encrypt4Rounds s))
def executeEncrypt4 (s : Cpu) : Cpu := execute (returnCode 8#64 4) (encrypt4Inverse s)

structure Encrypt4Access (base : Val) (s : Cpu) : Prop where
  prepare : Encrypt4PrepareAccess base s
  targets : EncryptRoundTargets base
  round : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds (encrypt4AtRounds s) r.val)
  inverse : EncryptBitsliceAccess base (encryptInverseEntry (encrypt4Rounds s)) true
  afterInverse : canonical (encryptPC base 0x81) = true
  savedOutsideData : ∀ (i : Fin 6) (j : Fin 8),
    64 ≤ (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val - encrypt4Buffer s).toNat
  linkOutsideData : ∀ j : Fin 8,
    64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - encrypt4Buffer s).toNat

private theorem encrypt_saved_base (s : Cpu) : savedBase s = encrypt4WorkTop s + 8#64 := by
  unfold encrypt4WorkTop callerStack
  rw [BitVec.sub_add_cancel]
  rfl

private theorem encrypt_work_top (s : Cpu) : encrypt4WorkTop s + 8#64 + 48#64 = s.regs.get .rsp := by
  rw [← encrypt_saved_base, savedBase, BitVec.sub_add_cancel]

private theorem encrypt_work_distance (sp : Val) (offset : Nat) (bound : offset + 360 < 2 ^ 64) :
    360 ≤ ((sp + BitVec.ofNat 64 offset) - (sp - 360#64)).toNat := by
  rw [BitVec.sub_eq_add_neg sp 360#64, crypto_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · omega
  · omega
where
  crypto_delta (sp : Val) (off : Nat) :
    sp + BitVec.ofNat 64 off - (sp + (-360#64)) = BitVec.ofNat 64 off + 360#64 := by
    rw [Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.sub_eq_add_neg, BitVec.neg_neg]

attribute [local irreducible] execute encrypt4AtRounds runEncryptRounds executeBitslice encryptInverseEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem encrypt4_rounds_from_prepare (base : Val) (s started : Cpu)
    (initial : encryptReadPlanes started (encrypt4Buffer s) =
      xorPlanes (bitslice (encryptReadPlanes s (encrypt4Buffer s))) (encrypt4Keys s 0))
    (schedule : encryptSchedule started = encrypt4Keys s) (key : started.regs.get .rbx = s.regs.get .rdi)
    (buffer : started.regs.get .rbp = encrypt4Buffer s) (stack : started.regs.get .rsp = encrypt4WorkTop s)
    (count : started.regs.get .r12 = 1#64) (cursor : started.rip = encryptPC base 0x3b)
    (active : started.ms = none)
    (prepFrame : ∀ p, OutsideEncrypt4Work s p → started.mem.read p = (pushedMemory s 6).read p)
    (targets : EncryptRoundTargets base) (access : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds started r.val))
    (apart : ∀ (r : Fin 11) (i j : Fin 8),
      OutsideEncrypt4Work s (laneAddress (s.regs.get .rdi + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val)) :
    let out := runEncryptRounds started 10
    encryptReadPlanes out (encrypt4Buffer s) =
      encryptPlanes (encrypt4Keys s) (bitslice (encryptReadPlanes s (encrypt4Buffer s))) ∧
    out.regs.get .rbp = encrypt4Buffer s ∧ out.regs.get .rsp = encrypt4WorkTop s ∧
    out.rip = encryptPC base 0x72 ∧ out.ms = none ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.read p = (pushedMemory s 6).read p) := by
  have keyOutside : EncryptScheduleOutside started := by
    intro r i j
    unfold encryptScheduleAddress
    rw [key]
    have geom := apart r i j
    exact ⟨by rw [buffer]; exact geom.buffer, by rw [stack]; exact geom.stack⟩
  have checked := encrypt_rounds_effect base started count cursor active targets access keyOutside 10 (by decide)
  dsimp only at checked ⊢
  generalize result : runEncryptRounds started 10 = rounds at checked ⊢
  obtain ⟨encrypted, saved, afterStack, _, afterLive, afterPC, roundsFrame⟩ := checked
  have sboxFinished : rounds.rip = encryptPC base 0x72 := afterPC
  have rhs : rounds.regs.get .rbp = encrypt4Buffer s := (saved .rbp (Or.inr (Or.inl rfl))).trans buffer
  have frameTop : rounds.regs.get .rsp = encrypt4WorkTop s := afterStack.trans stack
  refine ⟨?_, rhs, frameTop, sboxFinished, afterLive, ?_⟩
  · have input : encryptReadPlanes started (started.regs.get .rbp) =
        xorPlanes (bitslice (encryptReadPlanes s (encrypt4Buffer s))) (encrypt4Keys s 0) :=
        (congrArg (encryptReadPlanes started) buffer).trans initial
    have step : encryptRoundPrefix (encryptSchedule started) (encryptReadPlanes started (started.regs.get .rbp)) 10 =
        encryptRoundPrefix (encrypt4Keys s) (xorPlanes (bitslice (encryptReadPlanes s (encrypt4Buffer s))) (encrypt4Keys s 0)) 10 :=
        congrArg₂ (fun keys planes => encryptRoundPrefix keys planes 10) schedule input
    exact (congrArg (encryptReadPlanes rounds) buffer.symm).trans
      (encrypted.trans (step.trans (round_prefix_encrypt (encrypt4Keys s)
        (bitslice (encryptReadPlanes s (encrypt4Buffer s))))))
  · intro p away
    have outsideRound : OutsideEncryptRound started p := ⟨by rw [buffer]; exact away.buffer, by rw [stack]; exact away.stack⟩
    exact (roundsFrame p outsideRound).trans (prepFrame p away)

private theorem encrypt4_rounds_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0)
    (access : Encrypt4Access base s) :
    let out := encrypt4Rounds s
    encryptReadPlanes out (encrypt4Buffer s) =
      encryptPlanes (encrypt4Keys s) (bitslice (encryptReadPlanes s (encrypt4Buffer s))) ∧
    out.regs.get .rbp = encrypt4Buffer s ∧ out.regs.get .rsp = encrypt4WorkTop s ∧
    out.rip = encryptPC base 0x72 ∧ out.ms = none ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.read p = (pushedMemory s 6).read p) := by
  obtain ⟨initial, schedule, key, buffer, stack, count, cursor, active, frame⟩ := encrypt4_prepare_effect base s live pc access.prepare
  exact encrypt4_rounds_from_prepare base s (encrypt4AtRounds s) initial schedule key buffer stack
    count cursor active frame access.targets access.round (fun r i j => (access.prepare.scheduleOutside r i j).1)

set_option maxRecDepth 8192 in
private theorem encrypt4_body_from_rounds (base : Val) (s rounds : Cpu)
    (result : encryptReadPlanes rounds (encrypt4Buffer s) =
      encryptPlanes (encrypt4Keys s) (bitslice (encryptReadPlanes s (encrypt4Buffer s))))
    (rhs : rounds.regs.get .rbp = encrypt4Buffer s) (frameTop : rounds.regs.get .rsp = encrypt4WorkTop s)
    (sboxFinished : rounds.rip = encryptPC base 0x72) (afterLive : rounds.ms = none)
    (roundsFrame : ∀ p, OutsideEncrypt4Work s p → rounds.mem.read p = (pushedMemory s 6).read p)
    (transpose : canonical (encryptBitslicePC base) = true)
    (inverse : EncryptBitsliceAccess base (encryptInverseEntry rounds) true)
    (afterInverse : canonical (encryptPC base 0x81) = true)
    (outsideLink : ∀ (i j : Fin 8),
      8 ≤ (laneAddress (encrypt4Buffer s) i + BitVec.ofNat 64 j.val - encryptCallStack rounds).toNat) :
    let out := executeBitslice (encryptInverseEntry rounds)
    encryptReadPlanes out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)) ∧
    out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = encrypt4WorkTop s ∧ out.ms = none ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.read p = (pushedMemory s 6).read p) := by
  obtain ⟨call, data, _⟩ := encrypt_inverse_call_effect base rounds sboxFinished afterLive transpose
  have ptr : (encryptInverseEntry rounds).regs.get .rdi = encrypt4Buffer s := data.trans rhs
  obtain ⟨unpacked, _, stackRestored, active', _, transposeFrame⟩ :=
    encrypt_bitslice_call base rounds (encryptInverseEntry rounds) (encrypt4Buffer s) (encryptPC base 0x81) true call ptr
      inverse afterInverse outsideLink
  have atReturn : (executeBitslice (encryptInverseEntry rounds)).regs.get .rsp = encrypt4WorkTop s := stackRestored.trans frameTop
  have target : canonical ((encryptInverseEntry rounds).mem.readSize .q ((encryptInverseEntry rounds).regs.get .rsp)) = true := by
    rw [call.link]
    exact afterInverse
  obtain ⟨_, _, _, _, _, _, _, _, _, status⟩ := bitslice_leaf_effect (encryptInverseEntry rounds) base
    call.live call.pc inverse.branches inverse.literals inverse.workspace target
  refine ⟨?_, status, atReturn, active', ?_⟩
  · have undo : encryptReadPlanes (executeBitslice (encryptInverseEntry rounds)) (encrypt4Buffer s) =
        unbitslice (encryptReadPlanes rounds (encrypt4Buffer s)) := unpacked
    rw [undo, result, encryptWords]
  · intro p away
    have outsideTranspose : EncryptTransposeFootprint rounds (encrypt4Buffer s) p :=
      ⟨away.buffer, by rw [frameTop]; exact nested_transpose_distance _ _ away.stack⟩
    exact (transposeFrame p outsideTranspose).trans (roundsFrame p away)

private theorem encrypt4_body_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0)
    (access : Encrypt4Access base s) :
    let out := encrypt4Inverse s
    encryptReadPlanes out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)) ∧
    out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = encrypt4WorkTop s ∧ out.ms = none ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.read p = (pushedMemory s 6).read p) := by
  let rounds := encrypt4Rounds s
  obtain ⟨result, rhs, frameTop, sboxFinished, afterLive, roundsFrame⟩ := encrypt4_rounds_effect base s live pc access
  have callStack : encryptCallStack rounds = encryptCallStack (encrypt4Enter s) := by
    rw [encryptCallStack, encryptCallStack, frameTop]
    rw [encrypt4Enter, caller_enter_execution s _ _ live, (entered_caller_state s 8#64 4).2.2.1,
      Regs.get_set_same]
    rfl
  exact encrypt4_body_from_rounds base s rounds result rhs frameTop sboxFinished afterLive roundsFrame
    access.prepare.transpose access.inverse access.afterInverse (by rw [callStack]; exact access.prepare.bufferOutsideForwardLink)

set_option maxRecDepth 8192 in
private theorem encrypt4_restore_effect (s inverse : Cpu)
    (savedOutsideData : ∀ (i : Fin 6) (j : Fin 8),
      64 ≤ (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val - encrypt4Buffer s).toNat)
    (linkOutsideData : ∀ j : Fin 8, 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - encrypt4Buffer s).toNat)
    (value : encryptReadPlanes inverse (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)))
    (status : inverse.regs.get .rax = 0#64) (atReturn : inverse.regs.get .rsp = encrypt4WorkTop s) (active : inverse.ms = none)
    (bodyFrame : ∀ p, OutsideEncrypt4Work s p → inverse.mem.read p = (pushedMemory s 6).read p)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute (returnCode 8#64 4) inverse
    encryptReadPlanes out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)) ∧
    out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (∀ p, 64 ≤ (p - encrypt4Buffer s).toNat → 416 ≤ (p - (encrypt4WorkTop s - 360#64)).toNat →
      out.mem.read p = s.mem.read p) := by
  have link : inverse.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    have offset : s.regs.get .rsp + BitVec.ofNat 64 j = encrypt4WorkTop s + BitVec.ofNat 64 (56 + j) := by
      rw [← encrypt_work_top s, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.add_assoc 8#64 48#64 _, show 8#64 + 48#64 = BitVec.ofNat 64 56 from rfl]
    have stackAway : 360 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j - (encrypt4WorkTop s - 360#64)).toNat := by
      rw [offset]
      exact encrypt_work_distance _ _ (by omega)
    have before : 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j - savedBase s).toNat := by
      rw [← show savedBase s + 48#64 = s.regs.get .rsp from BitVec.sub_add_cancel _ _,
        BitVec.add_assoc, address_delta]
      simp only [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 48 + j < 2 ^ 64 by omega)]
      omega
    exact (bodyFrame _ ⟨linkOutsideData ⟨j, fits⟩, stackAway⟩).trans (encrypt4_pushes_outside s _ before)
  have safe : canonical (inverse.mem.readSize .q (inverse.regs.get .rsp + 8#64 + 48#64)) = true := by
    rwa [atReturn, encrypt_work_top, link]
  have rtr := caller_leave_execution inverse 8#64 4 active safe
  obtain ⟨outSP, outPC, outMem⟩ := restored_stack_and_link inverse 8#64 4
  dsimp only
  rw [rtr]
  refine ⟨?_, (restored_status inverse 8#64 4).trans status, ?_, ?_, (restored_live _ _ _).trans active, ?_, ?_⟩
  · unfold encryptReadPlanes
    rw [outMem]
    exact value
  · rw [outSP, atReturn, BitVec.add_assoc, show 8#64 + 56#64 = 64#64 from rfl]
    rw [encrypt4WorkTop, callerStack, BitVec.sub_sub]
    have same : s.regs.get .rsp - (48#64 + 8#64) + 64#64 =
        (s.regs.get .rsp - 56#64) + (56#64 + 8#64) := rfl
    rw [same, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [outPC, atReturn, encrypt_work_top, link]
  · intro i
    rw [restored_register, atReturn, ← encrypt_saved_base]
    change inverse.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    have stable : inverse.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j fits
      apply bodyFrame
      refine ⟨savedOutsideData i ⟨j, fits⟩, ?_⟩
      rw [encrypt_saved_base, BitVec.add_assoc, BitVec.add_assoc,
        ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact encrypt_work_distance _ _ (by unfold savedOffset; omega)
    rw [stable, ← frame_saved_memory .entry s, frame_saved_word]
  · intro p dataAway stackAway
    have savedAt : savedBase s = (encrypt4WorkTop s - 360#64) + BitVec.ofNat 64 368 := by
      rw [encrypt_saved_base]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have pushAway : 48 ≤ (p - savedBase s).toNat := by
      rw [savedAt]
      exact region_store_delta _ _ _ _ _ (by decide) stackAway
    rw [outMem]
    exact (bodyFrame p ⟨dataAway, Nat.le_trans (by decide) stackAway⟩).trans (encrypt4_pushes_outside s p pushAway)

theorem encrypt4_leaf_effect_with_status (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0)
    (access : Encrypt4Access base s) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := executeEncrypt4 s
    encryptReadPlanes out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)) ∧
    out.regs.get .rax = 0#64 ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (∀ p, 64 ≤ (p - encrypt4Buffer s).toNat → 416 ≤ (p - (encrypt4WorkTop s - 360#64)).toNat →
      out.mem.read p = s.mem.read p) := by
  obtain ⟨value, status, stack, active, frame⟩ := encrypt4_body_effect base s live pc access
  exact encrypt4_restore_effect s (encrypt4Inverse s) access.savedOutsideData access.linkOutsideData value status stack active frame ret

theorem encrypt4_leaf_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0)
    (access : Encrypt4Access base s) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := executeEncrypt4 s
    encryptReadPlanes out (encrypt4Buffer s) = encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (∀ p, 64 ≤ (p - encrypt4Buffer s).toNat → 416 ≤ (p - (encrypt4WorkTop s - 360#64)).toNat →
      out.mem.read p = s.mem.read p) := by
  have checked := encrypt4_leaf_effect_with_status base s live pc access ret
  exact ⟨checked.1, checked.2.2⟩

end Crypto.AES128CTR.X86_64
