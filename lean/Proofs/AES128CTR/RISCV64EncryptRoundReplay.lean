import Proofs.AES128CTR.RISCV64EncryptRound
import Proofs.AES128CTR.RISCV64SboxLeafReplay
import Proofs.AES128CTR.RISCV64MixLeafReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

set_option maxRecDepth 8192 in
theorem encrypt_round_fragments_checked :
    checkFragment .encrypt 0x54 (encryptSboxArguments ++ [encryptSboxCall]) = true ∧
    checkFragment .encrypt 0x5a (encryptMixArguments ++ [encryptMixCall]) = true ∧
    checkFragment .encrypt 0x7a encryptRoundLatch = true := by
  decide +kernel

private theorem sbox_entry_code (s : CPU) :
    runDecoded (encryptSboxArguments ++ [encryptSboxCall]) s = encryptSboxEntry s := by
  rw [run_append]
  rfl

private theorem mix_entry_code (s : CPU) :
    runDecoded (encryptMixArguments ++ [encryptMixCall]) s = encryptMixEntry s := by
  rw [run_append]
  rfl

structure EncryptRoundPermissions (s : CPU) (round : Fin 10) : Prop where
  stackRead : ∀ i : Fin 40, (Access.read (s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackWrite : ∀ i : Fin 40, (Access.write (s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  dataRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (encryptDataRegister s) i) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (encryptDataRegister s) i) .double).permitted s.mem = true
  keyRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (encryptRoundKey s round) i) .double).permitted s.mem = true

theorem encrypt_at (base : BitVec 64) (off : Nat) :
    encryptPC base off = CtrRoutine.encrypt.address base + BitVec.ofNat 64 off := by
  unfold encryptPC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem frame_address (sp : BitVec 64) (i : Nat) :
    sp - 112#64 + BitVec.ofNat 64 (8 * i) = sp - 320#64 + BitVec.ofNat 64 (8 * (26 + i)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

def encryptRoundEvents (s : CPU) : List (List Access) :=
  let sub := encryptSboxEntry s
  let ready := encryptMixEntry (encryptSubstituted s)
  ((((observations (encryptSboxArguments ++ [encryptSboxCall]) s ++ sboxEvents sub) ++
    observations (encryptMixArguments ++ [encryptMixCall]) (encryptSubstituted s)) ++ mixCallEvents ready) ++
    observations encryptRoundLatch (encryptMixed s))

private theorem selected_mem (s : CPU) : (mixSelected s).mem = s.mem := rfl

attribute [local irreducible] executeSbox executeMix runDecoded mixSelected

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem encrypt_round_observed (base : BitVec 64) (s : CPU) (round : Fin 10)
    (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (round.val + 1)) (geometry : EncryptRoundAccess s round)
    (perms : EncryptRoundPermissions s round)
    (selectorRead : ∀ mode, (Access.read (bitsliceDirectionAddress base mode) .double).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (encryptRoundEvents s) (executeEncryptRound s) ∧
      (encryptRoundEvents s).length ≤ 619 + 242 * sboxOperations.length := by
  let started := encryptSboxEntry s
  let substituted := encryptSubstituted s
  let raw := encryptMixEntry substituted
  let ready := mixSelected raw
  let mixed := encryptMixed s
  have subCall := encrypt_sbox_call_effect base s pc
  have callPC : s.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 0x54 := pc.trans (encrypt_at base _)
  have called := fragment_observed encrypt_round_fragments_checked.1 callPC code entry
    (DataGrants.no_memory _ _ (by decide +kernel))
  rw [sbox_entry_code] at called
  have stack : started.reg 2#5 = s.reg 2#5 := subCall.registers _ (Or.inl rfl)
  have subPerms : SboxPermissions started := by
    constructor <;> intro i
    · rw [sboxStack, stack]; exact called.permitted_after _ (perms.stackRead i)
    · rw [sboxStack, stack]; exact called.permitted_after _ (perms.stackWrite i)
    · rw [laneAddress, subCall.data]; exact called.permitted_after _ (perms.dataRead i)
    · rw [laneAddress, subCall.data]; exact called.permitted_after _ (perms.dataWrite i)
  obtain ⟨subRun, subSize⟩ := sbox_leaf_native_observed base started subCall.pc subPerms
    (called.keeps_code code) (called.keeps_exec entry)
  have front := called.append subRun
  obtain ⟨_, _, subPC, subSP, subSaves, _⟩ := sbox_leaf_effect started geometry.subBytes
  have afterSub : substituted.pc = encryptPC base 0x5a := by
    rw [show substituted.pc = _ from subPC, subCall.link, encrypt_sbox_return base aligned]
  have subStack : substituted.reg 2#5 = s.reg 2#5 := subSP.trans stack
  have subIndex : encryptRoundRegister substituted = encryptRoundRegister s :=
    (subSaves 3).trans (subCall.registers _ (Or.inr (Or.inr (Or.inr rfl))))
  have subSchedule : substituted.reg 9#5 = s.reg 9#5 :=
    (subSaves 1).trans (subCall.registers _ (Or.inr (Or.inl rfl)))
  have subData : encryptDataRegister substituted = encryptDataRegister s :=
    (subSaves 2).trans (subCall.registers _ (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨mixCall, key, selectorPtr⟩ := encrypt_mix_call_effect base substituted round afterSub (subIndex.trans index)
  have mixPC : substituted.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 0x5a := afterSub.trans (encrypt_at base _)
  have opened := fragment_observed encrypt_round_fragments_checked.2.1 mixPC
    (front.keeps_code code) (front.keeps_exec entry) (DataGrants.no_memory _ _ (by decide +kernel))
  rw [mix_entry_code] at opened
  have beforeMix := front.append opened
  have data : ready.reg 10#5 = encryptDataRegister s := (mix_selected_reg _ _ (by decide)).trans (mixCall.data.trans subData)
  have source : ready.reg 11#5 = encryptRoundKey s round := by
    rw [mix_selected_reg _ 11#5 (by decide), show raw.reg 11#5 = _ from key, encryptRoundKey, encryptRoundKey, subSchedule]
  have sameStack : ready.reg 2#5 = s.reg 2#5 := (mix_selected_reg _ _ (by decide)).trans ((mixCall.registers _ (Or.inl rfl)).trans subStack)
  have savedAddress (i : Fin 6) :
      mixStack ready + BitVec.ofNat 64 (64 + 8 * i.val) =
        s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * (34 + i.val)) := by
    rw [Crypto.AES128CTR.RISCV64.mixStack, sameStack, show 64 + 8 * i.val = 8 * (8 + i.val) by omega]
    simpa only [← Nat.add_assoc] using frame_address (s.reg 2#5) (8 + i.val)
  have scratchAddress (i : Fin 8) :
      mixLaneAddress (Crypto.AES128CTR.RISCV64.mixStack ready) i =
        s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * (26 + i.val)) := by
    rw [mixLaneAddress, Crypto.AES128CTR.RISCV64.mixStack, sameStack, frame_address]
  have grants : MixPermissions ready := by
    constructor <;> intro i
    · change (Access.read (_ + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted ready.mem = true
      rw [savedAddress, selected_mem]; exact beforeMix.permitted_after _ (perms.stackRead ⟨34 + i.val, by have := i.isLt; omega⟩)
    · change (Access.write (_ + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted ready.mem = true
      rw [savedAddress, selected_mem]; exact beforeMix.permitted_after _ (perms.stackWrite ⟨34 + i.val, by have := i.isLt; omega⟩)
    · rw [data, selected_mem]; exact beforeMix.permitted_after _ (perms.dataRead i)
    · rw [data, selected_mem]; exact beforeMix.permitted_after _ (perms.dataWrite i)
    · rw [source, selected_mem]; exact beforeMix.permitted_after _ (perms.keyRead i)
    · rw [scratchAddress, selected_mem]; exact beforeMix.permitted_after _ (perms.stackRead ⟨26 + i.val, by have := i.isLt; omega⟩)
    · rw [scratchAddress, selected_mem]; exact beforeMix.permitted_after _ (perms.stackWrite ⟨26 + i.val, by have := i.isLt; omega⟩)
  have selectorGrant : (Access.read (raw.reg 12#5) .double).permitted raw.mem = true := by
    rw [show raw.reg 12#5 = _ from selectorPtr]
    exact beforeMix.permitted_after _ (selectorRead _)
  obtain ⟨mixRun, mixSize⟩ := mix_call_observed base raw mixCall.pc selectorGrant geometry.mix grants
    (beforeMix.keeps_code code) (beforeMix.keeps_exec entry)
  have beforeLatch := beforeMix.append mixRun
  have atLatch : mixed.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 0x7a := by
    have out := (mix_leaf_effect ready geometry.mix).2.2.1
    rw [show mixed.pc = _ from out, mix_selected_reg _ 1#5 (by decide), mixCall.link, encrypt_mix_return base aligned, encrypt_at]
  have next := fragment_observed encrypt_round_fragments_checked.2.2 atLatch
    (beforeLatch.keeps_code code) (beforeLatch.keeps_exec entry) (DataGrants.no_memory _ _ (by decide +kernel))
  refine ⟨beforeLatch.append next, ?_⟩
  simp only [encryptRoundEvents, List.length_append, observations_length,
    show (encryptSboxArguments ++ [encryptSboxCall]).length = 2 by rfl,
    show (encryptMixArguments ++ [encryptMixCall]).length = 10 by rfl,
    show encryptRoundLatch.length = 3 by rfl]
  change 2 + (sboxEvents started).length + 10 + (mixCallEvents raw).length + 3 ≤ _
  omega

theorem encrypt_round_native (base : BitVec 64) (s : CPU) (round : Fin 10)
    (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (round.val + 1)) (geometry : EncryptRoundAccess s round)
    (perms : EncryptRoundPermissions s round)
    (selectorRead : ∀ mode, (Access.read (bitsliceDirectionAddress base mode) .double).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeEncryptRound s) ∧ events.length ≤ 619 + 242 * sboxOperations.length :=
  ⟨_, encrypt_round_observed base s round pc aligned index geometry perms selectorRead code entry⟩

def encryptRoundPublicRegisters : List Reg := [0#5, 2#5, 9#5, 18#5, 19#5]

private theorem encrypt_substituted_layout (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0x54)
    (aligned : base.toNat % 2 = 0) (apart : SboxLeafSeparation (encryptSboxEntry s)) :
    let out := encryptSubstituted s
    out.pc = encryptPC base 0x5a ∧ ∀ r, EncryptCallerRegister r → out.reg r = s.reg r := by
  have call := encrypt_sbox_call_effect base s pc
  obtain ⟨_, _, finish, sp, saves, _⟩ := sbox_leaf_effect (encryptSboxEntry s) apart
  refine ⟨by rw [show (encryptSubstituted s).pc = _ from finish, call.link, encrypt_sbox_return base aligned], ?_⟩
  intro r use
  have kept : (encryptSubstituted s).reg r = (encryptSboxEntry s).reg r := by
    rcases use with rfl | rfl | rfl | rfl
    · exact sp
    · exact saves 1
    · exact saves 2
    · exact saves 3
  exact kept.trans (call.registers r use)

set_option maxRecDepth 8192 in
private theorem encrypt_substitute_public (base : BitVec 64) {s t : CPU}
    (same : PublicFlow encryptRoundPublicRegisters s t) (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (a : SboxLeafSeparation (encryptSboxEntry s)) (b : SboxLeafSeparation (encryptSboxEntry t)) :
    observations (encryptSboxArguments ++ [encryptSboxCall]) s = observations (encryptSboxArguments ++ [encryptSboxCall]) t ∧
      sboxEvents (encryptSboxEntry s) = sboxEvents (encryptSboxEntry t) ∧
      PublicFlow encryptRoundPublicRegisters (encryptSubstituted s) (encryptSubstituted t) ∧
      (encryptSubstituted s).pc = encryptPC base 0x5a ∧ (encryptSubstituted t).pc = encryptPC base 0x5a ∧
      (∀ r, EncryptCallerRegister r → (encryptSubstituted s).reg r = s.reg r) ∧
      (∀ r, EncryptCallerRegister r → (encryptSubstituted t).reg r = t.reg r) := by
  have pcT := same.pc.symm.trans pc
  have init := public_fragment (ops := encryptSboxArguments ++ [encryptSboxCall]) (selected := []) (by decide +kernel) same
  have callS := encrypt_sbox_call_effect base s pc
  have callT := encrypt_sbox_call_effect base t pcT
  have subEntry : PublicFlow sboxPublicRegisters (encryptSboxEntry s) (encryptSboxEntry t) := by
    refine ⟨callS.pc.trans callT.pc.symm, ?_⟩
    intro r member
    simp only [sboxPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [callS.link, callT.link]
    · rw [callS.registers _ (Or.inl rfl), callT.registers _ (Or.inl rfl)]
      exact same.regs 2#5 (by simp [encryptRoundPublicRegisters])
    · rw [callS.data, callT.data]
      exact same.regs 18#5 (by simp [encryptRoundPublicRegisters])
  have subTrace := sbox_leaf_public_trace subEntry
  obtain ⟨afterSubS, subRegsS⟩ := encrypt_substituted_layout base s pc aligned a
  obtain ⟨afterSubT, subRegsT⟩ := encrypt_substituted_layout base t pcT aligned b
  have sameSub : PublicFlow encryptRoundPublicRegisters (encryptSubstituted s) (encryptSubstituted t) := by
    refine ⟨afterSubS.trans afterSubT.symm, ?_⟩
    intro r member
    by_cases zero : r = 0#5
    · subst r; exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · have kept : EncryptCallerRegister r := by
        simpa only [encryptRoundPublicRegisters, EncryptCallerRegister, List.mem_cons, List.not_mem_nil, or_false, zero, false_or] using member
      rw [subRegsS r kept, subRegsT r kept]
      exact same.regs r member
  exact ⟨init.1, subTrace, sameSub, afterSubS, afterSubT, subRegsS, subRegsT⟩

set_option maxRecDepth 8192 in
private theorem encrypt_mix_public (base : BitVec 64) {subS subT : CPU} (round : Fin 10)
    (sameSub : PublicFlow encryptRoundPublicRegisters subS subT)
    (afterSubS : subS.pc = encryptPC base 0x5a) (afterSubT : subT.pc = encryptPC base 0x5a)
    (subIndexS : encryptRoundRegister subS = BitVec.ofNat 64 (round.val + 1))
    (subIndexT : encryptRoundRegister subT = BitVec.ofNat 64 (round.val + 1))
    (a : MixLeafAccess (mixSelected (encryptMixEntry subS))) (b : MixLeafAccess (mixSelected (encryptMixEntry subT)))
    (selector : mixSelector (encryptMixEntry subS) = mixSelector (encryptMixEntry subT)) :
    observations (encryptMixArguments ++ [encryptMixCall]) subS = observations (encryptMixArguments ++ [encryptMixCall]) subT ∧
      mixCallEvents (encryptMixEntry subS) = mixCallEvents (encryptMixEntry subT) ∧
      observations encryptRoundLatch (executeMixCall (encryptMixEntry subS)) =
        observations encryptRoundLatch (executeMixCall (encryptMixEntry subT)) := by
  let mixS := encryptMixEntry subS
  let mixT := encryptMixEntry subT
  have mixArgs := public_fragment (ops := encryptMixArguments ++ [encryptMixCall]) (selected := []) (by decide +kernel) sameSub
  obtain ⟨mixCallS, keyS, modeS⟩ := encrypt_mix_call_effect base subS round afterSubS subIndexS
  obtain ⟨mixCallT, keyT, modeT⟩ := encrypt_mix_call_effect base subT round afterSubT subIndexT
  have sameMix : PublicFlow mixPublicRegisters mixS mixT := by
    refine ⟨mixCallS.pc.trans mixCallT.pc.symm, ?_⟩
    intro r member
    simp only [mixPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [mixCallS.link, mixCallT.link]
    · rw [mixCallS.registers _ (Or.inl rfl), mixCallT.registers _ (Or.inl rfl)]
      exact sameSub.regs 2#5 (by simp [encryptRoundPublicRegisters])
    · rw [mixCallS.data, mixCallT.data]
      exact sameSub.regs 18#5 (by simp [encryptRoundPublicRegisters])
    · rw [keyS, keyT, encryptRoundKey, encryptRoundKey, sameSub.regs 9#5 (by simp [encryptRoundPublicRegisters])]
    · rw [modeS, modeT]
  have mixTrace := mix_call_public_trace sameMix selector
  obtain ⟨_, _, endS, _, _, regsS, _⟩ := mix_leaf_effect (mixSelected mixS) a
  obtain ⟨_, _, endT, _, _, regsT, _⟩ := mix_leaf_effect (mixSelected mixT) b
  have atLatch : (executeMixCall mixS).pc = (executeMixCall mixT).pc := by
    rw [mix_selected_reg _ 1#5 (by decide)] at endS endT
    exact endS.trans ((congrArg (· &&& 0xfffffffffffffffe#64) (mixCallS.link.trans mixCallT.link.symm)).trans endT.symm)
  have sameIndex : (executeMixCall mixS).reg 19#5 = (executeMixCall mixT).reg 19#5 := by
    have left := (regsS 3).trans ((mix_selected_reg _ 19#5 (by decide)).trans (mixCallS.registers 19#5 (Or.inr (Or.inr (Or.inr rfl)))))
    have right := (regsT 3).trans ((mix_selected_reg _ 19#5 (by decide)).trans (mixCallT.registers 19#5 (Or.inr (Or.inr (Or.inr rfl)))))
    exact left.trans ((sameSub.regs 19#5 (by simp [encryptRoundPublicRegisters])).trans right.symm)
  have afterMix : PublicFlow [0#5, 19#5] (executeMixCall mixS) (executeMixCall mixT) := by
    refine ⟨atLatch, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact sameIndex
  have tail := (public_fragment (ops := encryptRoundLatch) (selected := []) (by decide +kernel) afterMix).1
  exact ⟨mixArgs.1, mixTrace, tail⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem encrypt_round_public_trace (base : BitVec 64) {s t : CPU} (round : Fin 10)
    (same : PublicFlow encryptRoundPublicRegisters s t) (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (round.val + 1))
    (a : EncryptRoundAccess s round) (b : EncryptRoundAccess t round) :
    encryptRoundEvents s = encryptRoundEvents t ∧ PublicFlow encryptRoundPublicRegisters (executeEncryptRound s) (executeEncryptRound t) := by
  have pcT := same.pc.symm.trans pc
  have indexT : encryptRoundRegister t = BitVec.ofNat 64 (round.val + 1) :=
    (same.regs 19#5 (by simp [encryptRoundPublicRegisters])).symm.trans index
  obtain ⟨init, subTrace, sameSub, afterSubS, afterSubT, subRegsS, subRegsT⟩ :=
    encrypt_substitute_public base same pc aligned a.subBytes b.subBytes
  have subIndexS : encryptRoundRegister (encryptSubstituted s) = BitVec.ofNat 64 (round.val + 1) :=
    (subRegsS _ (Or.inr (Or.inr (Or.inr rfl)))).trans index
  have subIndexT : encryptRoundRegister (encryptSubstituted t) = BitVec.ofNat 64 (round.val + 1) :=
    (subRegsT _ (Or.inr (Or.inr (Or.inr rfl)))).trans indexT
  obtain ⟨mixArgs, mixTrace, tail⟩ := encrypt_mix_public base round sameSub afterSubS afterSubT subIndexS subIndexT a.mix b.mix (a.selector.trans b.selector.symm)
  obtain ⟨_, keyAfterS, dataS, countS, stackS, doneS, _⟩ := encrypt_round_effect base s round pc aligned index a
  obtain ⟨_, keyAfterT, dataT, countT, stackT, doneT, _⟩ := encrypt_round_effect base t round pcT aligned indexT b
  refine ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append init subTrace)
    mixArgs) mixTrace) tail, doneS.trans doneT.symm, ?_⟩
  intro r member
  simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · rw [stackS, stackT]; exact same.regs 2#5 (by simp [encryptRoundPublicRegisters])
  · exact keyAfterS.trans ((same.regs 9#5 (by simp [encryptRoundPublicRegisters])).trans keyAfterT.symm)
  · exact dataS.trans ((same.regs 18#5 (by simp [encryptRoundPublicRegisters])).trans dataT.symm)
  · exact countS.trans countT.symm

end Crypto.AES128CTR.RISCV64
