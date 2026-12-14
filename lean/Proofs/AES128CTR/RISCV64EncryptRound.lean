import Proofs.AES128CTR.RISCV64EncryptCalls

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (region_store_delta)

def encryptSubstituted (s : CPU) : CPU := executeSbox (encryptSboxEntry s)
def encryptMixed (s : CPU) : CPU := executeMix (encryptMixEntry (encryptSubstituted s))
def executeEncryptRound (s : CPU) : CPU := runDecoded encryptRoundLatch (encryptMixed s)

def readPlanesAt (s : CPU) (base : BitVec 64) : Planes 64 :=
  fun i => s.mem.read64 (mixLaneAddress base i)

structure OutsideRound (s : CPU) (p : BitVec 64) : Prop where
  buffer : 64 ≤ (p - encryptDataRegister s).toNat
  stack : 320 ≤ (p - (s.reg 2#5 - 320#64)).toNat

structure EncryptRoundAccess (s : CPU) (n : Fin 10) : Prop where
  subBytes : SboxLeafSeparation (encryptSboxEntry s)
  mix : MixLeafAccess (encryptMixEntry (encryptSubstituted s))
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

attribute [local irreducible] executeSbox executeMix runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem encrypt_round_effect (base : BitVec 64) (s : CPU) (n : Fin 10)
    (atLoop : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (n.val + 1)) (access : EncryptRoundAccess s n) :
    let out := executeEncryptRound s
    readPlanesAt out (encryptDataRegister s) =
      mixRound (substitute (readPlanesAt s (encryptDataRegister s))) (readPlanesAt s (encryptRoundKey s n)) (n.val != 9) ∧
    encryptScheduleRegister out = encryptScheduleRegister s ∧ encryptDataRegister out = encryptDataRegister s ∧
    encryptRoundRegister out = BitVec.ofNat 64 (n.val + 2) ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.pc = encryptPC base (if n.val + 1 < 10 then 0x54 else 0x76) ∧
    (∀ p, OutsideRound s p → out.mem.cells p = s.mem.cells p) := by
  let entry := encryptSboxEntry s
  let sub := encryptSubstituted s
  let ready := encryptMixEntry sub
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
  obtain ⟨mixValue, mixSP, mixPC, _, mixData, mixSaves, mixMask⟩ := mix_leaf_effect ready access.mix
  have ptr : ready.reg 10#5 = encryptDataRegister s := mixCall.data.trans subBlock
  have mixKeyPtr : ready.reg 11#5 = encryptRoundKey s n := by
    rw [show ready.reg 11#5 = _ from mixKey, encryptRoundKey, encryptRoundKey, show sub.reg 9#5 = s.reg 9#5 from subSchedule]
  have mixResume : mixed.pc = encryptPC base 0x6e := by
    change (executeMix ready).pc = _
    rw [mixPC, mixCall.link, encrypt_mix_return base aligned]
  have mixStackReg : mixed.reg 2#5 = s.reg 2#5 := mixSP.trans ((mixCall.registers _ (Or.inl rfl)).trans subStack)
  have schedule : encryptScheduleRegister mixed = encryptScheduleRegister s :=
    (mixSaves 1).trans ((mixCall.registers _ (Or.inr (Or.inl rfl))).trans subSchedule)
  have data : encryptDataRegister mixed = encryptDataRegister s :=
    (mixSaves 2).trans ((mixCall.registers _ (Or.inr (Or.inr (Or.inl rfl)))).trans subBlock)
  have current : encryptRoundRegister mixed = BitVec.ofNat 64 (n.val + 1) :=
    (mixSaves 3).trans ((mixCall.registers _ (Or.inr (Or.inr (Or.inr rfl)))).trans (subIndex.trans index))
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
        rw [mixCall.mem, ptr, first.data]
      rw [visible]
      change (fun i => (executeSbox entry).mem.read64 (laneAddress entry i)) = _
      rw [value, input]
    have key : mixPlanes ready 11#5 = readPlanesAt s (encryptRoundKey s n) := by
      unfold mixPlanes readPlanesAt
      rw [mixCall.mem, mixKeyPtr]
      funext i
      apply read64_eq_of_cells
      intro j
      exact subFrame _ (access.key i j)
    have columns : mixColumnsEnabled ready = (n.val != 9) := by
      unfold mixColumnsEnabled
      rw [show ready.reg 12#5 = _ from flag]
      by_cases last : n.val = 9 <;> simp [last, encryptColumnMode]
    change readPlanesAt mixed (encryptDataRegister s) = _
    have got : readPlanesAt mixed (encryptDataRegister s) = mixPlanes mixed 10#5 := by
      unfold readPlanesAt mixPlanes
      rw [show mixed.reg 10#5 = _ from mixData, ptr]
    rw [got, show mixPlanes mixed 10#5 = _ from mixValue, after, key, columns]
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
      exact encrypt_pc_plus base 0x6e 8
  · intro p away
    change mixed.mem.cells p = s.mem.cells p
    have floor : mixStack ready = (s.reg 2#5 - 320#64) + BitVec.ofNat 64 208 := by
      rw [mixStack, mixCall.registers 2#5 (Or.inl rfl), subStack]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have stack : 112 ≤ (p - mixStack ready).toNat := by
      rw [floor]
      exact region_store_delta _ _ _ _ _ (by decide) away.stack
    exact (mixMask p (by rw [ptr]; exact away.buffer) stack).trans
      ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) mixCall.mem).trans (subFrame p away))

end Crypto.AES128CTR.RISCV64
