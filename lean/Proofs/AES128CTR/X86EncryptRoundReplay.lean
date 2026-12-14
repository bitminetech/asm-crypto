import Proofs.AES128CTR.X86EncryptRound
import Proofs.AES128CTR.X86SboxLeafReplay
import Proofs.AES128CTR.X86MixLeafReplay
import Proofs.AES128CTR.X86CallData

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted move move_effect)

theorem encrypt_at (base : Val) (off : Nat) :
    encryptPC base off = CtrRoutine.encrypt.address base + BitVec.ofNat 64 off := by
  unfold encryptPC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem encrypt_round_fragments_checked :
    checkFragment .encrypt 0x3b (encryptSboxArgs ++ [encryptSboxCall]) = true ∧
      checkFragment .encrypt 0x43 (encryptMixArgs ++ [encryptMixCall]) = true ∧
      checkFragment .encrypt 0x69 encryptRoundLatch = true := by
  decide +kernel

private theorem sbox_call_code (s : Cpu) :
    execute (encryptSboxArgs ++ [encryptSboxCall]) s = encryptSboxEntry s := by
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil, encryptSboxEntry]

private theorem mix_call_code (s : Cpu) :
    execute (encryptMixArgs ++ [encryptMixCall]) s = encryptMixEntry s := by
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil, encryptMixEntry]

structure EncryptRoundPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  stackRead : ∀ n, n + 8 ≤ 360 → DataPermitted a ⟨false, s.regs.get .rsp - 360#64 + BitVec.ofNat 64 n, 8⟩
  stackWrite : ∀ n, n + 8 ≤ 360 → DataPermitted a ⟨true, s.regs.get .rsp - 360#64 + BitVec.ofNat 64 n, 8⟩
  dataRead : ∀ n, n + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rbp + BitVec.ofNat 64 n, 8⟩
  dataWrite : ∀ n, n + 8 ≤ 64 → DataPermitted a ⟨true, s.regs.get .rbp + BitVec.ofNat 64 n, 8⟩
  keyRead : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (encryptMixKey s) i, 8⟩
  literals : MixLiteralPermissions base a
  selector : ∀ mode, DataPermitted a ⟨false, bitsliceDirectionAddress base mode, 8⟩

private theorem call_slot (s : Cpu) : encryptCallStack s = s.regs.get .rsp - 360#64 + BitVec.ofNat 64 352 := by
  unfold encryptCallStack
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem sbox_call_data (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (perms : EncryptRoundPermissions base a s) : DataGrants a (encryptSboxArgs ++ [encryptSboxCall]) s := by
  apply direct_call_data _ _ _ _
  · change (step (move .rdi .rbp) s).ms = none
    rw [move_effect _ _ _ live]
    exact live
  · decide +kernel
  · decide +kernel
  · change (step (move .rdi .rbp) s).regs.get .rsp = _
    rw [move_effect _ _ _ live, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp)]
  · change DataPermitted a ⟨true, encryptCallStack s, 8⟩
    rw [call_slot]
    exact perms.stackWrite 352 (by decide)

private theorem mix_call_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (grant : DataPermitted a ⟨true, encryptCallStack s, 8⟩) : DataGrants a (encryptMixArgs ++ [encryptMixCall]) s := by
  obtain ⟨_, _, _, regs, _, running, _⟩ := encrypt_mix_arguments s live
  exact direct_call_data _ _ _ _ running (by decide +kernel) (by decide +kernel)
    (regs .rsp (by decide) (by decide) (by decide) (by decide)) grant

private theorem sbox_call_permissions (base : Val) (a : Authority) (s ready : Cpu)
    (stack : ready.regs.get .rsp = encryptCallStack s) (data : ready.regs.get .rdi = s.regs.get .rbp)
    (perms : EncryptRoundPermissions base a s) : SboxPermissions a ready := by
  have frame : leafStack ready = s.regs.get .rsp - 360#64 + BitVec.ofNat 64 320 := by
    rw [leafStack, stack, encryptCallStack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have scratch : sboxStack ready = s.regs.get .rsp - 360#64 := by
    rw [sboxStack, frame, BitVec.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact perms.stackWrite _ (by have := i.isLt; omega)
  · intro i
    rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact perms.stackRead _ (by have := i.isLt; omega)
  · intro n inside; rw [scratch]; exact perms.stackRead n (by omega)
  · intro n inside; rw [scratch]; exact perms.stackWrite n (by omega)
  · intro n inside; rw [data]; exact perms.dataRead n inside
  · intro n inside; rw [data]; exact perms.dataWrite n inside

private theorem mix_call_permissions (base : Val) (a : Authority) (s ready : Cpu)
    (stack : ready.regs.get .rsp = encryptCallStack s) (data : ready.regs.get .rdi = s.regs.get .rbp)
    (key : ready.regs.get .rsi = encryptMixKey s) (perms : EncryptRoundPermissions base a s) : MixPermissions base a ready := by
  have scratch : mixStack ready = s.regs.get .rsp - 360#64 + BitVec.ofNat 64 280 := by
    rw [mixStack, stack, encryptCallStack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨perms.literals, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n inside; rw [data]; exact perms.dataRead n inside
  · intro i; rw [data]; exact perms.dataWrite _ (by have := i.isLt; omega)
  · intro n inside; rw [scratch, BitVec.add_assoc, ← BitVec.ofNat_add]; exact perms.stackRead _ (by omega)
  · intro n inside; rw [scratch, BitVec.add_assoc, ← BitVec.ofNat_add]; exact perms.stackWrite _ (by omega)
  · intro i; rw [key]; exact perms.keyRead i
  · rw [stack, call_slot]; exact perms.stackRead 352 (by decide)

def encryptRoundBudget : Nat := 612 + 321 * sboxOperations.length

def encryptRoundEvents (s : Cpu) : List Crypto.X86_64.Event :=
  (((observations (encryptSboxArgs ++ [encryptSboxCall]) s ++ sboxEvents (encryptSboxEntry s)) ++
    observations (encryptMixArgs ++ [encryptMixCall]) (encryptSubstituted s)) ++
    mixCallEvents (encryptMixEntry (encryptSubstituted s))) ++ observations encryptRoundLatch (encryptMixed s)

attribute [local irreducible] executeSbox executeMix encryptSboxEntry encryptMixEntry

set_option maxRecDepth 8192 in
theorem encrypt_round_observed (base : Val) (a : Authority) (s : Cpu) (round : Fin 10)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0x3b)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (round.val + 1)) (targets : EncryptRoundTargets base)
    (access : EncryptRoundAccess base s) (perms : EncryptRoundPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (encryptRoundEvents s) (executeEncryptRound s) ∧ (encryptRoundEvents s).length ≤ encryptRoundBudget := by
  let opened := encryptSboxEntry s
  let sub := encryptSubstituted s
  let raw := encryptMixEntry sub
  let ready := mixSelected raw
  let mixed := encryptMixed s
  obtain ⟨call, data, kept⟩ := encrypt_sbox_call_effect base s live pc targets.sbox
  have linked : (execute (encryptSboxArgs ++ [encryptSboxCall]) s).ms = none := by rw [sbox_call_code]; exact call.live
  have start := fragment_observed encrypt_round_fragments_checked.1 (pc.trans (encrypt_at base _))
    code entry (sbox_call_data base a s live perms) linked
  rw [sbox_call_code] at start
  have canReturn : canonical (opened.mem.readSize .q (opened.regs.get .rsp)) = true := by rw [call.link]; exact targets.afterSbox
  have sboxCode : canonicalSpan (opened.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by rw [call.pc]; exact targets.sboxCode
  obtain ⟨substituted, sboxSize⟩ := sbox_leaf_native_observed base a opened call.live call.pc access.sbox sboxCode canReturn
    (sbox_call_permissions base a s opened call.stack data perms) (start.keeps_code entry code) entry
  have front := start.append substituted
  obtain ⟨_, sp, cursor, savedCount, _, _, _, subLive, saved, _⟩ := sbox_leaf_effect opened call.live access.sbox sboxCode canReturn
  have subStack : sub.regs.get .rsp = s.regs.get .rsp := by rw [show sub.regs.get .rsp = _ from sp, call.stack, encryptCallStack, BitVec.sub_add_cancel]
  have subPC : sub.rip = encryptPC base 0x43 := cursor.trans call.link
  have subData : sub.regs.get .rbp = s.regs.get .rbp := (saved .rbp (Or.inr rfl)).trans (kept _ (by decide) (by decide))
  have subSchedule : sub.regs.get .rbx = s.regs.get .rbx := (saved .rbx (Or.inl rfl)).trans (kept _ (by decide) (by decide))
  have subCount : sub.regs.get .r12 = s.regs.get .r12 := savedCount.trans (kept _ (by decide) (by decide))
  obtain ⟨mix, mixData, mixKey, selectorPtr, mixRegs⟩ := encrypt_mix_call_effect base sub subLive subPC targets.mix
  have callSlot : encryptCallStack sub = encryptCallStack s := by unfold encryptCallStack; rw [subStack]
  have writable : DataPermitted a ⟨true, encryptCallStack sub, 8⟩ := by
    rw [callSlot, call_slot]
    exact perms.stackWrite 352 (by decide)
  have calledLive : (execute (encryptMixArgs ++ [encryptMixCall]) sub).ms = none := by rw [mix_call_code]; exact mix.live
  have called := fragment_observed encrypt_round_fragments_checked.2.1 (subPC.trans (encrypt_at base _))
    (front.keeps_code entry code) entry (mix_call_data a sub subLive writable) calledLive
  rw [mix_call_code] at called
  have ahead := front.append called
  have reg (r : GPR) (h : r ≠ .rdx) : ready.regs.get r = raw.regs.get r := mix_selected_reg _ _ h
  have mixStack : ready.regs.get .rsp = encryptCallStack s := (reg _ (by decide)).trans (mix.stack.trans callSlot)
  have key : ready.regs.get .rsi = encryptMixKey s := by
    rw [reg _ (by decide), show raw.regs.get .rsi = _ from mixKey, encryptMixKey, encryptMixKey, subSchedule, subCount]
  have back : canonical (raw.mem.readSize .q (raw.regs.get .rsp)) = true := by rw [mix.link]; exact targets.afterMix
  have read : DataPermitted a ⟨false, raw.regs.get .rdx, 8⟩ := by rw [selectorPtr]; exact perms.selector _
  have data : ready.regs.get .rdi = s.regs.get .rbp := (reg _ (by decide)).trans (mixData.trans subData)
  obtain ⟨computed, mixSize⟩ := mix_call_observed base a raw mix.pc mix.live read back access.mix
    (mix_call_permissions base a s ready mixStack data key perms) (ahead.keeps_code entry code) entry
  have before := ahead.append computed
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [reg _ (by decide)]; exact back
  obtain ⟨_, retained, mixPC', _, mixLive, _, _⟩ :=
    mix_leaf_effect base ready access.mix (mix_selected_pc base raw mix.pc) mix.live target
  have atLatch : mixed.rip = encryptPC base 0x69 := by
    exact mixPC'.trans (by rw [reg _ (by decide)]; exact mix.link)
  have mixIndex : mixed.regs.get .r12 = BitVec.ofNat 64 (round.val + 1) :=
    (retained _ (by decide) (by decide) (by decide)).trans
      ((reg _ (by decide)).trans ((mixRegs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (subCount.trans index)))
  obtain ⟨_, _, running, _⟩ := encrypt_round_latch_effect base mixed round mixLive mixIndex atLatch targets.loop
  have latchData : DataGrants a encryptRoundLatch mixed := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have last := fragment_observed encrypt_round_fragments_checked.2.2 (atLatch.trans (encrypt_at base _))
    (before.keeps_code entry code) entry latchData running
  change (sboxEvents (encryptSboxEntry s)).length ≤ _ at sboxSize
  change (mixCallEvents (encryptMixEntry (encryptSubstituted s))).length ≤ _ at mixSize
  exact ⟨before.append last, by
    simp only [encryptRoundEvents, encryptRoundBudget, List.length_append, observations_length,
      show (encryptSboxArgs ++ [encryptSboxCall]).length = 2 from rfl,
      show (encryptMixArgs ++ [encryptMixCall]).length = 10 from rfl, show encryptRoundLatch.length = 3 from rfl]
    omega⟩

theorem encrypt_round_native (base : Val) (a : Authority) (s : Cpu) (round : Fin 10)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0x3b)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (round.val + 1)) (targets : EncryptRoundTargets base)
    (access : EncryptRoundAccess base s) (perms : EncryptRoundPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeEncryptRound s) ∧ events.length ≤ encryptRoundBudget :=
  ⟨_, encrypt_round_observed base a s round live pc index targets access perms code entry⟩

private theorem encrypt_latch_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations encryptRoundLatch s = observations encryptRoundLatch t := by
  let straight :=  encryptRoundLatch.take 2
  let jump : Instr := ⟨.jcc .be (-55#64), 2⟩
  have active (u : Cpu) (live : u.ms = none) : (execute straight u).ms = none := by
    change (step ⟨.bin .cmp .q (.reg .r12) (.imm 10#64), 4⟩ (step ⟨.un .inc .q (.reg .r12), 3⟩ u)).ms = none
    rw [step_inc_reg _ _ live, step_cmp_reg_imm _ _ _ (by exact live)]
    exact live
  change observations (straight ++ [jump]) s = observations (straight ++ [jump]) t
  exact public_final_instruction (known := []) ⟨pc, by simp⟩ (by decide +kernel) (active s liveS) (active t liveT) (fun _ => rfl)

def encryptRoundPublicRegisters : List GPR := [.rsp, .rbp, .rbx, .r12]

set_option maxRecDepth 8192 in
theorem encrypt_round_public_trace (base : Val) {s t : Cpu}
    (same : PublicRegisters encryptRoundPublicRegisters s t)
    (pc : s.rip = encryptPC base 0x3b) (liveS : s.ms = none) (liveT : t.ms = none)
    (targets : EncryptRoundTargets base) (a : EncryptRoundAccess base s) (b : EncryptRoundAccess base t) :
    encryptRoundEvents s = encryptRoundEvents t := by
  have pcT := same.pc.symm.trans pc
  have stack := same.values .rsp (by simp [encryptRoundPublicRegisters])
  have ptr := same.values .rbp (by simp [encryptRoundPublicRegisters])
  have key := same.values .rbx (by simp [encryptRoundPublicRegisters])
  have index := same.values .r12 (by simp [encryptRoundPublicRegisters])
  have argLive (u : Cpu) (live : u.ms = none) : (execute encryptSboxArgs u).ms = none := by
    change (step (move .rdi .rbp) u).ms = none
    rw [move_effect _ _ _ live]
    exact live
  have callSP (u : Cpu) (live : u.ms = none) : (execute encryptSboxArgs u).regs.get .rsp = u.regs.get .rsp := by
    change (step (move .rdi .rbp) u).regs.get .rsp = _
    rw [move_effect _ _ _ live, Regs.get_set_ne _ _ _ _ (by decide : .rdi ≠ GPR.rsp)]
  have calls := direct_call_public (args := encryptSboxArgs) 0x5cd#64 same.pc
    (by decide +kernel) (argLive s liveS) (argLive t liveT) ((callSP s liveS).trans (stack.trans (callSP t liveT).symm))
  obtain ⟨sboxS, dataS, keepS⟩ := encrypt_sbox_call_effect base s liveS pc targets.sbox
  obtain ⟨sboxT, dataT, keepT⟩ := encrypt_sbox_call_effect base t liveT pcT targets.sbox
  have spanS : canonicalSpan ((encryptSboxEntry s).rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [sboxS.pc]; exact targets.sboxCode
  have spanT : canonicalSpan ((encryptSboxEntry t).rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [sboxT.pc]; exact targets.sboxCode
  have stackSlot : encryptCallStack s = encryptCallStack t := congrArg (· - 8#64) stack
  have sboxInputs : PublicRegisters [.rsp, .rdi] (encryptSboxEntry s) (encryptSboxEntry t) := by
    refine ⟨sboxS.pc.trans sboxT.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact sboxS.stack.trans (stackSlot.trans sboxT.stack.symm)
    · exact dataS.trans (ptr.trans dataT.symm)
  have sub := sbox_leaf_public_trace sboxInputs sboxS.live sboxT.live a.sbox b.sbox spanS
  have returnS : canonical ((encryptSboxEntry s).mem.readSize .q ((encryptSboxEntry s).regs.get .rsp)) = true := by
    rw [sboxS.link]; exact targets.afterSbox
  have returnT : canonical ((encryptSboxEntry t).mem.readSize .q ((encryptSboxEntry t).regs.get .rsp)) = true := by
    rw [sboxT.link]; exact targets.afterSbox
  obtain ⟨_, spS, subPCs, countS, _, _, _, runningS, savedS, _⟩ :=
    sbox_leaf_effect (encryptSboxEntry s) sboxS.live a.sbox spanS returnS
  obtain ⟨_, spT, subPCt, countT, _, _, _, runningT, savedT, _⟩ :=
    sbox_leaf_effect (encryptSboxEntry t) sboxT.live b.sbox spanT returnT
  have afterS : (encryptSubstituted s).rip = encryptPC base 0x43 := subPCs.trans sboxS.link
  have afterT : (encryptSubstituted t).rip = encryptPC base 0x43 := subPCt.trans sboxT.link
  have subSPs : (encryptSubstituted s).regs.get .rsp = s.regs.get .rsp := by
    rw [show (encryptSubstituted s).regs.get .rsp = _ from spS, sboxS.stack, encryptCallStack, BitVec.sub_add_cancel]
  have subSPt : (encryptSubstituted t).regs.get .rsp = t.regs.get .rsp := by
    rw [show (encryptSubstituted t).regs.get .rsp = _ from spT, sboxT.stack, encryptCallStack, BitVec.sub_add_cancel]
  have subPtrS : (encryptSubstituted s).regs.get .rbp = s.regs.get .rbp := (savedS .rbp (Or.inr rfl)).trans (keepS _ (by decide) (by decide))
  have subPtrT : (encryptSubstituted t).regs.get .rbp = t.regs.get .rbp := (savedT .rbp (Or.inr rfl)).trans (keepT _ (by decide) (by decide))
  have subKeyS : (encryptSubstituted s).regs.get .rbx = s.regs.get .rbx := (savedS .rbx (Or.inl rfl)).trans (keepS _ (by decide) (by decide))
  have subKeyT : (encryptSubstituted t).regs.get .rbx = t.regs.get .rbx := (savedT .rbx (Or.inl rfl)).trans (keepT _ (by decide) (by decide))
  have subIndexS : (encryptSubstituted s).regs.get .r12 = s.regs.get .r12 := countS.trans (keepS _ (by decide) (by decide))
  have subIndexT : (encryptSubstituted t).regs.get .r12 = t.regs.get .r12 := countT.trans (keepT _ (by decide) (by decide))
  obtain ⟨_, _, _, regsS, _, goS, _⟩ := encrypt_mix_arguments (encryptSubstituted s) runningS
  obtain ⟨_, _, _, regsT, _, goT, _⟩ := encrypt_mix_arguments (encryptSubstituted t) runningT
  have mixArgs := direct_call_public (args := encryptMixArgs) 0xea7#64 (afterS.trans afterT.symm) (by decide +kernel) goS goT
    ((regsS .rsp (by decide) (by decide) (by decide) (by decide)).trans (subSPs.trans
      (stack.trans (subSPt.symm.trans (regsT .rsp (by decide) (by decide) (by decide) (by decide)).symm))))
  obtain ⟨mixS, dataS', keyS', modeS, _⟩ := encrypt_mix_call_effect base (encryptSubstituted s) runningS afterS targets.mix
  obtain ⟨mixT, dataT', keyT', modeT, _⟩ := encrypt_mix_call_effect base (encryptSubstituted t) runningT afterT targets.mix
  have mixInputs : PublicRegisters [.rdi, .rsp, .rdx, .rsi] (encryptMixEntry (encryptSubstituted s)) (encryptMixEntry (encryptSubstituted t)) := by
    refine ⟨mixS.pc.trans mixT.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [dataS', dataT', subPtrS, subPtrT, ptr]
    · rw [mixS.stack, mixT.stack, encryptCallStack, encryptCallStack, subSPs, subSPt, stack]
    · rw [modeS, modeT, subIndexS, subIndexT, index]
    · rw [keyS', keyT', encryptMixKey, encryptMixKey, subKeyS, subKeyT, subIndexS, subIndexT, key, index]
  have selector : mixSelector (encryptMixEntry (encryptSubstituted s)) =
      mixSelector (encryptMixEntry (encryptSubstituted t)) := by rw [a.selector, b.selector, index]
  have mixed := mix_call_public_trace base mixInputs selector mixS.pc mixS.live mixT.live a.mix b.mix
  let zs := mixSelected (encryptMixEntry (encryptSubstituted s))
  let zt := mixSelected (encryptMixEntry (encryptSubstituted t))
  have backS : canonical (zs.mem.readSize .q (zs.regs.get .rsp)) = true := by
    change canonical ((encryptMixEntry (encryptSubstituted s)).mem.readSize .q ((mixSelected _).regs.get .rsp)) = true
    rw [mix_selected_reg _ _ (by decide), mixS.link]
    exact targets.afterMix
  have backT : canonical (zt.mem.readSize .q (zt.regs.get .rsp)) = true := by
    change canonical ((encryptMixEntry (encryptSubstituted t)).mem.readSize .q ((mixSelected _).regs.get .rsp)) = true
    rw [mix_selected_reg _ _ (by decide), mixT.link]
    exact targets.afterMix
  obtain ⟨_, _, pcS, _, atS, _, _⟩ := mix_leaf_effect base zs a.mix (mix_selected_pc base _ mixS.pc) mixS.live backS
  obtain ⟨_, _, pcT', _, atT, _, _⟩ := mix_leaf_effect base zt b.mix (mix_selected_pc base _ mixT.pc) mixT.live backT
  have exitS : (encryptMixed s).rip = encryptPC base 0x69 := pcS.trans (by
    change (encryptMixEntry (encryptSubstituted s)).mem.readSize .q ((mixSelected _).regs.get .rsp) = _
    rw [mix_selected_reg _ _ (by decide), mixS.link])
  have exitT : (encryptMixed t).rip = encryptPC base 0x69 := pcT'.trans (by
    change (encryptMixEntry (encryptSubstituted t)).mem.readSize .q ((mixSelected _).regs.get .rsp) = _
    rw [mix_selected_reg _ _ (by decide), mixT.link])
  have latch := encrypt_latch_public (exitS.trans exitT.symm) atS atT
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append calls sub) mixArgs) mixed) latch

end Crypto.AES128CTR.X86_64
