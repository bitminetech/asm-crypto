import Proofs.AES128CTR.RISCV64EncryptCalls
import Proofs.AES128CTR.RISCV64MixCall

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (region_store_delta)

def encryptSubstituted (s : CPU) : CPU := executeSbox (encryptSboxEntry s)
def encryptMixed (s : CPU) : CPU := executeMixCall (encryptMixEntry (encryptSubstituted s))
def executeEncryptRound (s : CPU) : CPU := runDecoded encryptRoundLatch (encryptMixed s)

def readPlanesAt (s : CPU) (base : BitVec 64) : Planes 64 :=
  fun i => s.mem.read64 (mixLaneAddress base i)

structure OutsideRound (s : CPU) (p : BitVec 64) : Prop where
  buffer : 64 ≤ (p - encryptDataRegister s).toNat
  stack : 320 ≤ (p - (s.reg 2#5 - 320#64)).toNat

structure EncryptRoundAccess (s : CPU) (n : Fin 10) : Prop where
  subBytes : SboxLeafSeparation (encryptSboxEntry s)
  mix : MixLeafAccess (mixSelected (encryptMixEntry (encryptSubstituted s)))
  selector : mixSelector (encryptMixEntry (encryptSubstituted s)) = encryptColumnMode n
  key : ∀ (i j : Fin 8),
    OutsideRound s (mixLaneAddress (encryptRoundKey s n) i + BitVec.ofNat 64 j.val)

theorem sbox_leaf_frame (s : CPU) (apart : SboxLeafSeparation s) (p : BitVec 64)
    (stack : 320 ≤ (p - sboxStack s).toNat) (data : 64 ≤ (p - s.reg 10#5).toNat) :
    (executeSbox s).mem.cells p = s.mem.cells p := by
  have stays := (sbox_leaf_effect s apart).2.2.2.2.2
  apply stays p
  · unfold sboxSavedBase
    exact region_store_delta _ _ _ _ _ (by decide) stack
  · intro i
    have sp := (sbox_inputs_effect (runDecoded sboxFrameSave s)).2.2.2.1.trans (sbox_save_effect s).2.2.1
    change (sboxEntry s).reg 2#5 = sboxStack s at sp
    rw [sboxSlotBase, sp]
    have bound := i.isLt
    exact region_store_delta _ _ _ _ _ (by unfold sboxSlot; omega) stack
  · exact data

private theorem selected_mem (s : CPU) : (mixSelected s).mem = s.mem := rfl

private theorem mixed_eq (s : CPU) :
    encryptMixed s = executeMix (mixSelected (encryptMixEntry (encryptSubstituted s))) := rfl

attribute [local irreducible] executeSbox executeMix runDecoded mixSelected encryptMixed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1100000 in
theorem encrypt_round_effect (base : BitVec 64) (s : CPU) (n : Fin 10)
    (atLoop : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (n.val + 1)) (access : EncryptRoundAccess s n) :
    let out := executeEncryptRound s
    readPlanesAt out (encryptDataRegister s) =
      mixRound (substitute (readPlanesAt s (encryptDataRegister s))) (readPlanesAt s (encryptRoundKey s n)) (n.val != 9) ∧
    encryptScheduleRegister out = encryptScheduleRegister s ∧ encryptDataRegister out = encryptDataRegister s ∧
    encryptRoundRegister out = BitVec.ofNat 64 (n.val + 2) ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.pc = encryptPC base (if n.val + 1 < 10 then 0x54 else 0x82) ∧
    (∀ p, OutsideRound s p → out.mem.cells p = s.mem.cells p) := by
  let entry := encryptSboxEntry s
  let sub := encryptSubstituted s
  let call := encryptMixEntry sub
  let ready := mixSelected call
  let mixed := encryptMixed s
  have first := encrypt_sbox_call_effect base s atLoop
  obtain ⟨value, _, subPC, subSP, subSaves, _⟩ := sbox_leaf_effect entry access.subBytes
  have afterSub : sub.pc = encryptPC base 0x5a := by
    change (executeSbox entry).pc = _
    rw [subPC, first.link, encrypt_sbox_return base aligned]
  have subStack : sub.reg 2#5 = s.reg 2#5 := subSP.trans (first.registers _ (Or.inl rfl))
  have subSchedule : encryptScheduleRegister sub = encryptScheduleRegister s :=
    (subSaves 1).trans (first.registers _ (Or.inr (Or.inl rfl)))
  have subBlock : encryptDataRegister sub = encryptDataRegister s :=
    (subSaves 2).trans (first.registers _ (Or.inr (Or.inr (Or.inl rfl))))
  have subIndex : encryptRoundRegister sub = encryptRoundRegister s :=
    (subSaves 3).trans (first.registers _ (Or.inr (Or.inr (Or.inr rfl))))
  have subFrame (p : BitVec 64) (away : OutsideRound s p) : sub.mem.cells p = s.mem.cells p := by
    have data : 64 ≤ (p - entry.reg 10#5).toNat := by rw [first.data]; exact away.buffer
    have stack : 320 ≤ (p - sboxStack entry).toNat := by
      rw [sboxStack, first.registers 2#5 (Or.inl rfl)]
      exact away.stack
    exact (sbox_leaf_frame entry access.subBytes p stack data).trans
      (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) first.mem)
  obtain ⟨mixCall, mixKey, flag⟩ := encrypt_mix_call_effect base sub n afterSub (subIndex.trans index)
  obtain ⟨mixValue, mixSP, mixPC, _, _, mixSaves, mixMask⟩ := mix_leaf_effect ready access.mix
  have reg (r : Reg) (h : r ≠ 12#5) : ready.reg r = call.reg r := mix_selected_reg _ _ h
  have ptr : ready.reg 10#5 = encryptDataRegister s := (reg _ (by decide)).trans (mixCall.data.trans subBlock)
  have mixKeyPtr : ready.reg 11#5 = encryptRoundKey s n := by
    rw [reg _ (by decide), show call.reg 11#5 = _ from mixKey, encryptRoundKey, encryptRoundKey, show sub.reg 9#5 = s.reg 9#5 from subSchedule]
  have mixedBody : mixed = executeMix ready := mixed_eq s
  have mixResume : mixed.pc = encryptPC base 0x7a := by
    rw [mixedBody]
    rw [mixPC, reg _ (by decide), mixCall.link, encrypt_mix_return base aligned]
  have readyMem : ready.mem = sub.mem := (selected_mem call).trans mixCall.mem
  have mixStackReg : mixed.reg 2#5 = s.reg 2#5 := (congrArg (fun st : CPU => st.reg 2#5) mixedBody).trans (mixSP.trans ((reg _ (by decide)).trans ((mixCall.registers _ (Or.inl rfl)).trans subStack)))
  have schedule : encryptScheduleRegister mixed = encryptScheduleRegister s :=
    (congrArg encryptScheduleRegister mixedBody).trans ((mixSaves 1).trans ((reg _ (by decide)).trans ((mixCall.registers _ (Or.inr (Or.inl rfl))).trans subSchedule)))
  have data : encryptDataRegister mixed = encryptDataRegister s :=
    (congrArg encryptDataRegister mixedBody).trans ((mixSaves 2).trans ((reg _ (by decide)).trans ((mixCall.registers _ (Or.inr (Or.inr (Or.inl rfl)))).trans subBlock)))
  have current : encryptRoundRegister mixed = BitVec.ofNat 64 (n.val + 1) :=
    (congrArg encryptRoundRegister mixedBody).trans ((mixSaves 3).trans ((reg _ (by decide)).trans ((mixCall.registers _ (Or.inr (Or.inr (Or.inr rfl)))).trans (subIndex.trans index))))
  have latch := encrypt_round_latch_effect mixed n current
  unfold executeEncryptRound
  change let out := runDecoded encryptRoundLatch mixed; _
  rw [latch]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have input : sourcePlanes entry = readPlanesAt s (encryptDataRegister s) := by
      unfold sourcePlanes laneAddress readPlanesAt mixLaneAddress
      rw [first.mem, first.data]
    have after : mixPlanes ready 10#5 = substitute (readPlanesAt s (encryptDataRegister s)) := by
      have visible : mixPlanes ready 10#5 = fun i => sub.mem.read64 (laneAddress entry i) := by
        unfold mixPlanes laneAddress mixLaneAddress
        rw [readyMem, ptr, first.data]
      rw [visible]
      change (fun i => (executeSbox entry).mem.read64 (laneAddress entry i)) = _
      rw [value, input]
    have key : mixPlanes ready 11#5 = readPlanesAt s (encryptRoundKey s n) := by
      unfold mixPlanes readPlanesAt
      rw [readyMem, mixKeyPtr]
      funext i
      apply read64_eq_of_cells
      intro j
      exact subFrame _ (access.key i j)
    have columns : mixColumnsEnabled ready = (n.val != 9) := by
      rw [show mixColumnsEnabled ready = _ from mix_selected_mode call, access.selector]
      by_cases last : n.val = 9 <;> simp [last, encryptColumnMode]
    change readPlanesAt mixed (encryptDataRegister s) = _
    rw [mixedBody]
    calc
      _ = readPlanesAt (executeMix ready) (ready.reg 10#5) := congrArg (readPlanesAt (executeMix ready)) ptr.symm
      _ = mixRound (mixPlanes ready 10#5) (mixPlanes ready 11#5) (mixColumnsEnabled ready) := mixValue
      _ = _ := by rw [after, key, columns]
  · change (((mixed.put 19#5 _).put 5#5 10#64).reg 9#5) = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_neg]
    exact schedule
  · change (((mixed.put 19#5 _).put 5#5 10#64).reg 18#5) = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_neg]
    exact data
  · change (((mixed.put 19#5 _).put 5#5 10#64).reg 19#5) = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · change (((mixed.put 19#5 _).put 5#5 10#64).reg 2#5) = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_neg]
    exact mixStackReg
  · rw [mixResume]
    by_cases more : n.val + 1 < 10
    · rw [if_pos more, if_pos more]
      unfold encryptPC
      rw [BitVec.add_assoc]
      rfl
    · rw [if_neg more, if_neg more]
      exact encrypt_pc_plus base 0x7a 8
  · intro p away
    change mixed.mem.cells p = s.mem.cells p
    have floor : mixStack ready = (s.reg 2#5 - 320#64) + BitVec.ofNat 64 208 := by
      rw [mixStack, reg _ (by decide), mixCall.registers 2#5 (Or.inl rfl), subStack]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have stack : 112 ≤ (p - mixStack ready).toNat := by
      rw [floor]
      exact region_store_delta _ _ _ _ _ (by decide) away.stack
    rw [mixedBody]
    exact (mixMask p (by rw [ptr]; exact away.buffer) stack).trans
      ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) readyMem).trans (subFrame p away))

end Crypto.AES128CTR.RISCV64
