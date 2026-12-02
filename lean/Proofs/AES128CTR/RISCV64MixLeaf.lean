import Proofs.AES128CTR.RISCV64MixBeforeKey

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (region_store_delta address_delta)

def mixEnter (s : CPU) : CPU := runMixMaskSetup (runDecoded mixSaveCode s)
def mixBody (s : CPU) : CPU := runMixKey (mixBeforeKey (mixEnter s)) 8
def executeMix (s : CPU) : CPU := runDecoded mixRestoreCode (mixBody s)

structure MixLeafAccess (s : CPU) : Prop where
  dataOutsideStack : ∀ i j : Fin 8,
    112 ≤ (mixLaneAddress (s.reg 10#5) i + BitVec.ofNat 64 j.val - mixStack s).toNat
  scratchOutsideData : mixColumnsEnabled s = true → ∀ i j k : Fin 8,
    8 ≤ (mixLaneAddress (mixStack s) i + BitVec.ofNat 64 k.val - mixLaneAddress (s.reg 10#5) j).toNat
  savesOutsideData : ∀ (i : Fin 6) (j : Fin 8),
    64 ≤ (mixStack s + BitVec.ofNat 64 (64 + 8 * i.val) + BitVec.ofNat 64 j.val - s.reg 10#5).toNat
  keyOutsideStack : ∀ i j : Fin 8,
    112 ≤ (mixLaneAddress (s.reg 11#5) i + BitVec.ofNat 64 j.val - mixStack s).toNat
  keyOutsideData : MixKeySeparation s

private theorem mix_enter_effect (s : CPU) :
    let out := mixEnter s
    out.mem = mixSaveMemory s ∧ out.pc = s.pc + 0xf6#64 ∧ MixMasks out ∧ out.reg 5#5 = 0#64 ∧
    out.reg 2#5 = mixStack s ∧ (∀ r, MixArgument r → r ≠ 2#5 → out.reg r = s.reg r) := by
  let save := runDecoded mixSaveCode s
  obtain ⟨memory, pc, stack, regs⟩ := mix_save_effect s
  obtain ⟨masks, mem, cursor, initial, data, key, mode, link, sp⟩ := mix_mask_setup_effect save
  refine ⟨mem.trans memory, ?_, masks, initial, sp.trans stack, ?_⟩
  · change (runMixMaskSetup save).pc = _
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  · intro r kept nonstack
    have value : (mixEnter s).reg r = save.reg r := by
      rcases kept with rfl | rfl | rfl | rfl | rfl
      · exact link
      · exact sp
      · exact data
      · exact key
      · exact mode
    exact value.trans (regs r nonstack)

private theorem mix_save_byte_outside (s : CPU) (p : BitVec 64) (away : 112 ≤ (p - mixStack s).toNat) :
    (mixSaveMemory s).cells p = s.mem.cells p := by
  apply mix_save_outside
  unfold mixSaveBase
  exact region_store_delta _ _ _ _ _ (by decide) away

attribute [local irreducible] runMixKey mixBeforeKey mixEnter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem mix_leaf_effect (s : CPU) (access : MixLeafAccess s) :
    let out := executeMix s
    mixPlanes out 10#5 = mixRound (mixPlanes s 10#5) (mixPlanes s 11#5) (mixColumnsEnabled s) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧
    out.reg 1#5 = s.reg 1#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
    (∀ i, out.reg (mixSavedRegister i) = s.reg (mixSavedRegister i)) ∧
    (∀ p, 64 ≤ (p - s.reg 10#5).toNat → 112 ≤ (p - mixStack s).toNat → out.mem.cells p = s.mem.cells p) := by
  let start := mixEnter s
  let prepared := mixBeforeKey start
  let body := mixBody s
  obtain ⟨memory, _, masks, count, stack, kept⟩ := mix_enter_effect s
  have data : start.reg 10#5 = s.reg 10#5 := kept _ (Or.inr (Or.inr (Or.inl rfl))) (by decide)
  have key : start.reg 11#5 = s.reg 11#5 := kept _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide)
  have mode : mixColumnsEnabled start = mixColumnsEnabled s := by
    unfold mixColumnsEnabled
    rw [kept 12#5 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide)]
  have separates : mixColumnsEnabled start = true → MixPlaneSeparation (start.reg 10#5) (start.reg 2#5) := by
    intro active
    rw [data, stack]
    refine ⟨?_, access.scratchOutsideData (mode.symm.trans active)⟩
    intro i j k
    exact region_store_delta _ _ _ _ _ (by have := j.isLt; omega) (access.dataOutsideStack i k)
  have prep := mix_before_key_effect start count masks separates
  have prepData : prepared.reg 10#5 = s.reg 10#5 := (prep.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans data
  have prepKey : prepared.reg 11#5 = s.reg 11#5 := (prep.regs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans key
  have prepStack : prepared.reg 2#5 = mixStack s := (prep.regs _ (Or.inr (Or.inl rfl))).trans stack
  have outsideKey : MixKeySeparation prepared := by
    unfold MixKeySeparation keyLoopDataRegister keyLoopKeyRegister
    simp only [Bool.false_eq_true, if_false]
    rw [prepData, prepKey]
    exact access.keyOutsideData
  have keyRun := mix_key_effect prepared 8 (by decide) prep.count outsideKey
  have bodyFrame (p : BitVec 64) (dataAway : 64 ≤ (p - s.reg 10#5).toNat) (scratchAway : 64 ≤ (p - mixStack s).toNat) :
      body.mem.cells p = (mixSaveMemory s).cells p := by
    have safe : OutsideMixWrites start p := ⟨by rwa [data], fun _ => by rwa [stack]⟩
    exact (keyRun.outside p (by change 64 ≤ (p - prepared.reg 10#5).toNat; rwa [prepData])).trans
      ((prep.outside p safe).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) memory))
  have bodySP : body.reg 2#5 = mixStack s :=
    (keyRun.regs _ (arguments_survive_key _ (Or.inr (Or.inl rfl)))).trans prepStack
  have bodyData : body.reg 10#5 = s.reg 10#5 :=
    (keyRun.regs _ (arguments_survive_key _ (Or.inr (Or.inr (Or.inl rfl))))).trans prepData
  have bodyLink : body.reg 1#5 = s.reg 1#5 :=
    (keyRun.regs _ (arguments_survive_key _ (Or.inl rfl))).trans
      ((prep.regs _ (Or.inl rfl)).trans (kept _ (Or.inl rfl) (by decide)))
  obtain ⟨finalMem, finalPC, finalSP, finalReg, restored⟩ := mix_restore_effect body
  have retData : (executeMix s).reg 10#5 = body.reg 10#5 := finalReg _ (by decide) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, retData.trans bodyData, ?_, ?_⟩
  · have input : mixPlanes start 10#5 = mixPlanes s 10#5 := by
      funext i
      unfold mixPlanes
      rw [data, memory]
      apply read64_eq_of_cells
      intro j
      exact mix_save_byte_outside s _ (access.dataOutsideStack i j)
    have roundKey : mixPlanes prepared 11#5 = mixPlanes s 11#5 := by
      funext i
      unfold mixPlanes
      rw [prepKey]
      apply read64_eq_of_cells
      intro j
      have keyStack := access.keyOutsideStack i j
      have safe : OutsideMixWrites start (mixLaneAddress (s.reg 11#5) i + BitVec.ofNat 64 j.val) :=
        ⟨by rw [data]; exact access.keyOutsideData i j,
          fun _ => by rw [stack]; exact Nat.le_trans (by decide) keyStack⟩
      exact (prep.outside _ safe).trans
        ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells _) memory).trans (mix_save_byte_outside s _ keyStack))
    have result : mixPlanes (executeMix s) 10#5 = mixPlanes body 10#5 := by
      unfold mixPlanes
      rw [retData, show (executeMix s).mem = body.mem from finalMem]
    rw [result]
    funext i
    rw [show mixPlanes body 10#5 i = _ from keyRun.data i, if_pos i.isLt]
    unfold xorPlanes
    simp only [keyLoopDataRegister, keyLoopKeyRegister, Bool.false_eq_true, if_false]
    rw [show mixPlanes prepared 10#5 = _ from prep.data, roundKey, mode, input]
    rfl
  · rw [show (executeMix s).reg 2#5 = _ from finalSP, bodySP, mixStack, BitVec.sub_add_cancel]
  · rw [show (executeMix s).pc = _ from finalPC, bodyLink]
  · exact (finalReg _ (by decide) (by decide +kernel)).trans bodyLink
  · intro i
    have read : body.mem.read64 (mixStack s + BitVec.ofNat 64 (64 + 8 * i.val)) =
        (mixSaveMemory s).read64 (mixStack s + BitVec.ofNat 64 (64 + 8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      apply bodyFrame _ (access.savesOutsideData i j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta]
      have offset : 64 + 8 * i.val + j.val < 2 ^ 64 := by have := i.isLt; have := j.isLt; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offset]
      omega
    rw [show (executeMix s).reg (mixSavedRegister i) = _ from restored i, bodySP, read, mix_saved_word]
  · intro p dataAway stackAway
    have keptMem := congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) finalMem
    exact keptMem.trans ((bodyFrame p dataAway (Nat.le_trans (by decide) stackAway)).trans
      (mix_save_byte_outside s p stackAway))

end Crypto.AES128CTR.RISCV64
