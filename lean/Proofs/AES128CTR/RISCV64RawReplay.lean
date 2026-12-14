import Proofs.AES128CTR.RISCV64RawLoop
import Proofs.AES128CTR.RISCV64SubWordReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.Poly1305.RISCV64 (PublicFlow)

open Crypto.RISCV64 (CPU Access)

set_option maxRecDepth 8192 in
theorem raw_fragments_checked :
    checkFragment .expand 0x36 expandLoadPrevious = true ∧
      checkFragment .expand 0x8e expandRcon = true ∧
      checkFragment .expand 0x9c (expandStoreWord ++ expandWordLatch) = true := by
  decide +kernel

def rawWordBudget : Nat := 31 + subWordBudget

private def rawIndex (s : CPU) : CPU :=
  let shifted := (s.advance 4).put 5#5 (s.reg 19#5 <<< 2)
  (shifted.advance 2).put 5#5 (shifted.reg 5#5 + shifted.reg 2#5)

private theorem raw_index (s : CPU) : (rawIndex s).reg 5#5 = expandWordAddress s := by
  simp (config := {decide := true}) [rawIndex, Crypto.RISCV64.reg_put, expandWordAddress, BitVec.add_comm]

private theorem previous_data (s : CPU)
    (read : (Access.read (expandWordAddress s - 4#64) .word).permitted s.mem = true) :
    DataGrants expandLoadPrevious s := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, True.intro⟩
  change ([Access.read ((rawIndex s).reg 5#5 + (-4#64)) .word]).all (Access.permitted s.mem) = true
  simpa only [List.all_cons, List.all_nil, Bool.and_true, raw_index, ← BitVec.sub_eq_add_neg] using read

private theorem rcon_data (s : CPU)
    (word : (Access.read (subWordBuffer s) .word).permitted s.mem = true)
    (constant : (Access.read (s.reg 20#5) .byte).permitted s.mem = true) : DataGrants expandRcon s := by
  let ready := (s.advance 4).put 21#5 ((s.mem.read32 (subWordBuffer s)).zeroExtend 64)
  have stable : ready.reg 20#5 = s.reg 20#5 := by simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  refine ⟨?_, ?_, rfl, rfl, True.intro⟩
  · change ([Access.read (subWordBuffer s) .word]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using word
  · change ([Access.read (ready.reg 20#5 + 0#64) .byte]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, stable, BitVec.add_zero] using constant

private theorem store_data (s : CPU)
    (old : (Access.read (expandWordAddress s - 16#64) .word).permitted s.mem = true)
    (write : (Access.write (expandWordAddress s) .word).permitted s.mem = true) :
    DataGrants (expandStoreWord ++ expandWordLatch) s := by
  rw [data_grants_append]
  refine ⟨⟨rfl, rfl, ?_, rfl, ?_, True.intro⟩, DataGrants.no_memory _ _ (by decide +kernel)⟩
  · change ([Access.read ((rawIndex s).reg 5#5 + (-16#64)) .word]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, raw_index, ← BitVec.sub_eq_add_neg] using old
  · let atIndex := rawIndex s
    let loaded := (atIndex.advance 4).put 6#5 ((s.mem.read32 (atIndex.reg 5#5 + (-16#64))).zeroExtend 64)
    let combined := (loaded.advance 4).put 21#5 (loaded.reg 21#5 ^^^ loaded.reg 6#5)
    have pointer : combined.reg 5#5 = expandWordAddress s := by
      simpa (config := {decide := true}) only [combined, loaded, atIndex, Crypto.RISCV64.reg_put,
        Crypto.RISCV64.reg_advance, if_false] using raw_index s
    change ([Access.write (combined.reg 5#5 + 0#64) .word]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, pointer] using write

private def subWordSetupCode : List Op := expandRotateWord ++ clearSubWord ++ [storeSubWord]

private theorem subword_setup_code (s : CPU) : runDecoded subWordSetupCode s = subWordPrepare s := by
  unfold subWordSetupCode subWordPrepare
  rw [run_append, run_append]
  rfl

private theorem subword_setup_data {base} (s : CPU) (perms : SubWordPermissions base s)
    (write : (Access.write (subWordBuffer s) .word).permitted s.mem = true) : DataGrants subWordSetupCode s := by
  let rotated := runDecoded expandRotateWord s
  let cleared := runDecoded clearSubWord rotated
  have stable : rotated.reg 2#5 = s.reg 2#5 :=
    run_keeps_register _ _ _ (by decide +kernel)
  have clearedSP : cleared.reg 2#5 = rotated.reg 2#5 :=
    run_keeps_register _ _ _ (by decide +kernel)
  unfold subWordSetupCode
  rw [data_grants_append, data_grants_append, run_append]
  refine ⟨⟨DataGrants.no_memory _ _ (by decide +kernel), ?_⟩, ?_⟩
  · apply DataGrants.of_plane_words _ _ 2#5 176 true (FixedOperands.of_check (by decide +kernel)) (by decide +kernel)
    intro i
    change (Access.write (rotated.reg 2#5 + BitVec.ofNat 64 (176 + 8 * i.val)) .double).permitted rotated.mem = true
    rw [stable, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact run_permitted_after _ _ _ (perms.dataWrite i)
  · refine ⟨?_, True.intro⟩
    change ([Access.write (cleared.reg 2#5 + 176#64) .word]).all (Access.permitted cleared.mem) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true, clearedSP, stable]
    exact run_permitted_after _ _ _ (run_permitted_after _ _ _ write)

structure RawWordPermissions (base : BitVec 64) (s : CPU) (n : Fin 40) : Prop where
  previous : (Access.read (rawWordAddress s (n.val + 3)) .word).permitted s.mem = true
  old : (Access.read (rawWordAddress s n.val) .word).permitted s.mem = true
  output : (Access.write (rawWordAddress s (n.val + 4)) .word).permitted s.mem = true
  subWord : SubWordPermissions base s
  subRead : (Access.read (subWordBuffer s) .word).permitted s.mem = true
  subWrite : (Access.write (subWordBuffer s) .word).permitted s.mem = true
  constant : n.val % 4 = 0 → (Access.read (s.reg 20#5) .byte).permitted s.mem = true

attribute [local irreducible] subWordPrepare runDecoded

private def rotationEvents (s : CPU) : List (List Access) :=
  (observations subWordSetupCode s ++ subWordEvents (subWordPrepare s)) ++ observations expandRcon (rotateSubWord s)

private def prepareWordEvents (s : CPU) (n : Fin 40) : List (List Access) :=
  observations expandLoadPrevious s ++
    if n.val % 4 = 0 then rotationEvents (runDecoded expandLoadPrevious s) else []

private def rawWordEvents (s : CPU) (n : Fin 40) : List (List Access) :=
  prepareWordEvents s n ++ observations (expandStoreWord ++ expandWordLatch) (prepareExpandWord s n)

def rawExpansionEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => rawExpansionEvents s n ++ if bound : n < 40 then rawWordEvents (runRawExpansion s n) ⟨n, bound⟩ else []

set_option maxRecDepth 8192 in
private theorem rotation_native (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x48) (aligned : base.toNat % 2 = 0)
    (access : SubWordAccess (subWordPrepare s)) (perms : SubWordPermissions base s)
    (wordWrite : (Access.write (subWordBuffer s) .word).permitted s.mem = true)
    (wordRead : (Access.read (subWordBuffer s) .word).permitted s.mem = true)
    (constant : (Access.read (s.reg 20#5) .byte).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (rotationEvents s) (runDecoded expandRcon (rotateSubWord s)) ∧
      (rotationEvents s).length ≤ 18 + subWordBudget := by
  let prepared := subWordPrepare s
  let rotated := rotateSubWord s
  have began := fragment_observed subword_fragments_checked.1 (pc.trans (expand_at base _))
    code entry (subword_setup_data s perms wordWrite)
  change CtrNativeRun base s (observations subWordSetupCode s) (runDecoded subWordSetupCode s) at began
  rw [subword_setup_code] at began
  have position : prepared.pc = expandPC base 0x6c := by
    have p := linear_run_pc subWordSetupCode s (by decide +kernel)
    rw [subword_setup_code, pc, show (subWordSetupCode.map Op.width).sum = 36 by decide +kernel, expand_pc_plus] at p
    exact p
  have kept (r : Crypto.RISCV64.Reg) (safe : r = 2#5 ∨ r = 20#5) : prepared.reg r = s.reg r := by
    change (subWordPrepare s).reg r = s.reg r
    rw [← subword_setup_code]
    apply run_keeps_register
    rcases safe with rfl | rfl
    · exact fun op h => of_decide_eq_true (List.all_eq_true.mp
        (show subWordSetupCode.all (fun i => decide (i.registerTarget ≠ some 2#5)) = true by decide +kernel) op h)
    · exact fun op h => of_decide_eq_true (List.all_eq_true.mp
        (show subWordSetupCode.all (fun i => decide (i.registerTarget ≠ some 20#5)) = true by decide +kernel) op h)
  obtain ⟨substituted, bodySize⟩ := subword_observed base prepared position aligned access (perms.transport began (kept _ (Or.inl rfl)))
    (began.keeps_code code) (began.keeps_exec entry)
  have through := began.append substituted
  obtain ⟨_, sp, cursor, regs, _⟩ := subword_execution_effect base prepared position aligned access
  have atRcon : rotated.pc = expandPC base 0x8e := cursor
  have data : subWordBuffer rotated = subWordBuffer s := congrArg (· + 176#64) (sp.trans (kept _ (Or.inl rfl)))
  have roundConstant : rotated.reg 20#5 = s.reg 20#5 := (regs _ (Or.inr (Or.inr (Or.inr rfl)))).trans (kept _ (Or.inr rfl))
  have rights := rcon_data rotated (by rw [data]; exact through.permitted_after _ wordRead)
    (by rw [roundConstant]; exact through.permitted_after _ constant)
  have back := fragment_observed raw_fragments_checked.2.1 (atRcon.trans (expand_at base _))
    (through.keeps_code code) (through.keeps_exec entry) rights
  refine ⟨through.append back, ?_⟩
  simp only [rotationEvents, List.length_append, observations_length,
    show subWordSetupCode.length = 14 by decide +kernel, show expandRcon.length = 4 by rfl]
  change 14 + (subWordEvents prepared).length + 4 ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem prepare_word_native (base : BitVec 64) (s : CPU) (n : Fin 40)
    (pc : s.pc = expandPC base 0x36) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4))
    (aligned : base.toNat % 2 = 0) (access : ExpandWordAccess s n) (perms : RawWordPermissions base s n)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (prepareWordEvents s n) (prepareExpandWord s n) ∧
      (prepareWordEvents s n).length ≤ 23 + subWordBudget := by
  let loaded := runDecoded expandLoadPrevious s
  have read : (Access.read (expandWordAddress s - 4#64) .word).permitted s.mem = true := by
    rw [(expand_word_addresses s n index).1]
    exact perms.previous
  have opened := fragment_observed raw_fragments_checked.1 (pc.trans (expand_at base _)) code entry (previous_data s read)
  have first : expandLoadPrevious.length = 5 := rfl
  unfold prepareExpandWord
  by_cases rotate : n.val % 4 = 0
  · rw [if_pos rotate]
    obtain ⟨_, _, regs, cursor⟩ := expand_load_previous_effect base s n pc index
    have next : loaded.pc = expandPC base 0x48 := by rw [show loaded.pc = _ from cursor, if_pos rotate]
    have stack : loaded.reg 2#5 = s.reg 2#5 := regs _ (by decide) (by decide) (by decide)
    have buffer : subWordBuffer loaded = subWordBuffer s := congrArg (· + 176#64) stack
    have const : loaded.reg 20#5 = s.reg 20#5 := regs _ (by decide) (by decide) (by decide)
    obtain ⟨transformed, tailSize⟩ := rotation_native base loaded next aligned (access.transform rotate)
      (perms.subWord.transport opened stack)
      (by rw [buffer]; exact opened.permitted_after _ perms.subWrite)
      (by rw [buffer]; exact opened.permitted_after _ perms.subRead)
      (by rw [const]; exact opened.permitted_after _ (perms.constant rotate))
      (opened.keeps_code code) (opened.keeps_exec entry)
    rw [prepareWordEvents, if_pos rotate]
    refine ⟨opened.append transformed, ?_⟩
    simp only [List.length_append, observations_length, first]
    change 5 + (rotationEvents loaded).length ≤ _
    omega
  · rw [if_neg rotate, prepareWordEvents, if_neg rotate, List.append_nil]
    exact ⟨opened, by rw [observations_length, first]; omega⟩

attribute [local irreducible] prepareExpandWord executeExpandWord

set_option maxRecDepth 8192 in
private theorem raw_word_native (base : BitVec 64) (s : CPU) (n : Fin 40)
    (pc : s.pc = expandPC base 0x36) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4))
    (aligned : base.toNat % 2 = 0) (access : ExpandWordAccess s n) (perms : RawWordPermissions base s n)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (rawWordEvents s n) (executeExpandWord s n) ∧ (rawWordEvents s n).length ≤ rawWordBudget := by
  let prepared := prepareExpandWord s n
  obtain ⟨front, headSize⟩ := prepare_word_native base s n pc index aligned access perms code entry
  obtain ⟨effect, cursor⟩ := prepare_expand_word_effect base s n pc index aligned access
  obtain ⟨_, low, high⟩ := expand_word_addresses prepared n (effect.index.trans index)
  have input : (Access.read (expandWordAddress prepared - 16#64) .word).permitted prepared.mem = true := by
    rw [low, rawWordAddress, effect.stack]
    exact front.permitted_after _ perms.old
  have out : (Access.write (expandWordAddress prepared) .word).permitted prepared.mem = true := by
    rw [high, rawWordAddress, effect.stack]
    exact front.permitted_after _ perms.output
  have back := fragment_observed raw_fragments_checked.2.2 (cursor.trans (expand_at base _))
    (front.keeps_code code) (front.keeps_exec entry) (store_data prepared input out)
  rw [run_append] at back
  have result : CtrNativeRun base prepared (observations (expandStoreWord ++ expandWordLatch) prepared) (executeExpandWord s n) := by
    simpa only [executeExpandWord, prepared, appendExpandWord] using back
  refine ⟨front.append result, ?_⟩
  simp only [rawWordEvents, rawWordBudget, List.length_append, observations_length,
    show (expandStoreWord ++ expandWordLatch).length = 8 by rfl]
  omega

structure RawExpansionPermissions (base : BitVec 64) (s : CPU) : Prop where
  read : ∀ i : Fin 44, (Access.read (rawWordAddress s i.val) .word).permitted s.mem = true
  write : ∀ i : Fin 44, (Access.write (rawWordAddress s i.val) .word).permitted s.mem = true
  subWord : SubWordPermissions base s
  subRead : (Access.read (subWordBuffer s) .word).permitted s.mem = true
  subWrite : (Access.write (subWordBuffer s) .word).permitted s.mem = true
  constants : ∀ i : Fin 10, (Access.read (s.reg 20#5 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true

set_option maxRecDepth 8192 in
theorem raw_expansion_observed (base : BitVec 64) (s : CPU) (key : Crypto.Reference.AES128Key)
    (pc : s.pc = expandPC base 0x36) (aligned : base.toNat % 2 = 0) (index : s.reg 19#5 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords key).getD i.val 0)
    (constants : ExpansionConstants s) (perms : RawExpansionPermissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 40) (access : RawExpansionAccess s n) :
    CtrNativeRun base s (rawExpansionEvents s n) (runRawExpansion s n) ∧ (rawExpansionEvents s n).length ≤ rawWordBudget * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let slot : Fin 40 := ⟨n, by omega⟩
    let prior := runRawExpansion s n
    obtain ⟨front, headSize⟩ := ih (by omega) (fun j h => access j (by omega))
    have before := raw_expansion_effect base s key n (by omega) pc aligned index initial constants (fun j h => access j (by omega))
    have atWord : prior.pc = expandPC base 0x36 := by rw [before.pc, if_pos (by omega : n < 40)]
    have buffer : subWordBuffer prior = subWordBuffer s := congrArg (· + 176#64) before.stack
    have granted : RawWordPermissions base prior slot := by
      constructor
      · rw [rawWordAddress, before.stack]
        exact front.permitted_after _ (perms.read ⟨n + 3, by omega⟩)
      · rw [rawWordAddress, before.stack]
        exact front.permitted_after _ (perms.read ⟨n, by omega⟩)
      · rw [rawWordAddress, before.stack]
        exact front.permitted_after _ (perms.write ⟨n + 4, by omega⟩)
      · exact perms.subWord.transport front before.stack
      · rw [buffer]; exact front.permitted_after _ perms.subRead
      · rw [buffer]; exact front.permitted_after _ perms.subWrite
      · intro rotate
        have valid : (n + 3) / 4 < 10 := by change n % 4 = 0 at rotate; omega
        rw [before.roundConstant]
        exact front.permitted_after _ (perms.constants ⟨(n + 3) / 4, valid⟩)
    obtain ⟨back, tailSize⟩ := raw_word_native base prior slot atWord before.cursor aligned (access slot (by exact Nat.lt_succ_self n))
      granted (front.keeps_code code) (front.keeps_exec entry)
    rw [show runRawExpansion s (n + 1) = executeExpandWord prior slot from dif_pos (show n < 40 by omega)]
    rw [rawExpansionEvents, dif_pos (show n < 40 by omega)]
    refine ⟨front.append back, ?_⟩
    rw [List.length_append, Nat.mul_succ]
    change (rawExpansionEvents s n).length + (rawWordEvents prior slot).length ≤ _
    omega

theorem raw_expansion_native (base : BitVec 64) (s : CPU) (key : Crypto.Reference.AES128Key)
    (pc : s.pc = expandPC base 0x36) (aligned : base.toNat % 2 = 0) (index : s.reg 19#5 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords key).getD i.val 0)
    (constants : ExpansionConstants s) (perms : RawExpansionPermissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (n : Nat) (bound : n ≤ 40) (access : RawExpansionAccess s n) :
    ∃ events, CtrNativeRun base s events (runRawExpansion s n) ∧ events.length ≤ rawWordBudget * n :=
  ⟨_, raw_expansion_observed base s key pc aligned index initial constants perms code entry n bound access⟩

set_option maxRecDepth 8192 in
private theorem rotation_public (base : BitVec 64) {s t : CPU} (same : PublicFlow expansionPublicRegisters s t)
    (pc : s.pc = expandPC base 0x48) (aligned : base.toNat % 2 = 0)
    (a : SubWordAccess (subWordPrepare s)) (b : SubWordAccess (subWordPrepare t)) :
    rotationEvents s = rotationEvents t ∧
      PublicFlow expansionPublicRegisters (runDecoded expandRcon (rotateSubWord s)) (runDecoded expandRcon (rotateSubWord t)) := by
  have setup := public_fragment (ops := subWordSetupCode) (selected := expansionPublicRegisters) (by decide +kernel) same
  have ready := setup.2
  rw [subword_setup_code, subword_setup_code] at ready
  have position := linear_run_pc subWordSetupCode s (by decide +kernel)
  rw [subword_setup_code, pc, show (subWordSetupCode.map Op.width).sum = 36 by decide +kernel, expand_pc_plus] at position
  have sub := subword_public_trace base ready position aligned a b
  have update := public_fragment (ops := expandRcon) (selected := expansionPublicRegisters) (by decide +kernel) sub.2
  exact ⟨congrArg₂ List.append (congrArg₂ List.append setup.1 sub.1) update.1, update.2⟩

set_option maxRecDepth 8192 in
private theorem raw_word_public (base : BitVec 64) {s t : CPU} (n : Fin 40)
    (same : PublicFlow expansionPublicRegisters s t)
    (pc : s.pc = expandPC base 0x36) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4)) (aligned : base.toNat % 2 = 0)
    (a : ExpandWordAccess s n) (b : ExpandWordAccess t n) :
    rawWordEvents s n = rawWordEvents t n ∧ PublicFlow expansionPublicRegisters (executeExpandWord s n) (executeExpandWord t n) := by
  have front := public_fragment (ops := expandLoadPrevious) (selected := expansionPublicRegisters) (by decide +kernel) same
  have prepared : prepareWordEvents s n = prepareWordEvents t n ∧ PublicFlow expansionPublicRegisters (prepareExpandWord s n) (prepareExpandWord t n) := by
    by_cases rotate : n.val % 4 = 0
    · obtain ⟨_, _, _, cursor⟩ := expand_load_previous_effect base s n pc index
      have atRotate : (runDecoded expandLoadPrevious s).pc = expandPC base 0x48 := by rw [cursor, if_pos rotate]
      have step := rotation_public base front.2 atRotate aligned (a.transform rotate) (b.transform rotate)
      simp only [prepareWordEvents, prepareExpandWord, if_pos rotate]
      exact ⟨congrArg₂ List.append front.1 step.1, step.2⟩
    · simp only [prepareWordEvents, prepareExpandWord, if_neg rotate, List.append_nil]
      exact front
  have result := public_fragment (ops := expandStoreWord ++ expandWordLatch) (selected := expansionPublicRegisters)
    (by decide +kernel) prepared.2
  exact ⟨congrArg₂ List.append prepared.1 result.1, by simpa only [run_append, executeExpandWord, appendExpandWord] using result.2⟩

set_option maxRecDepth 8192 in
theorem raw_expansion_public_trace (base : BitVec 64) {s t : CPU} (key : Crypto.Reference.AES128Key)
    (same : PublicFlow expansionPublicRegisters s t) (pc : s.pc = expandPC base 0x36) (aligned : base.toNat % 2 = 0)
    (index : s.reg 19#5 = 4#64) (initial : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords key).getD i.val 0)
    (constants : ExpansionConstants s) (n : Nat) (bound : n ≤ 40) (a : RawExpansionAccess s n) (b : RawExpansionAccess t n) :
    rawExpansionEvents s n = rawExpansionEvents t n ∧ PublicFlow expansionPublicRegisters (runRawExpansion s n) (runRawExpansion t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    let word : Fin 40 := ⟨n, by omega⟩
    have accessS : RawExpansionAccess s n := fun j h => a j (by omega)
    have prev := ih (by omega) accessS (fun j h => b j (by omega))
    have layout := raw_expansion_effect base s key n (by omega) pc aligned index initial constants accessS
    have start : (runRawExpansion s n).pc = expandPC base 0x36 := by rw [layout.pc, if_pos (by omega : n < 40)]
    have wordTrace := raw_word_public base word prev.2 start layout.cursor aligned (a word (Nat.lt_succ_self n)) (b word (Nat.lt_succ_self n))
    simp only [rawExpansionEvents, dif_pos (show n < 40 by omega)]
    refine ⟨congrArg₂ List.append prev.1 wordTrace.1, ?_⟩
    rw [show runRawExpansion s (n + 1) = executeExpandWord (runRawExpansion s n) word from dif_pos (show n < 40 by omega),
      show runRawExpansion t (n + 1) = executeExpandWord (runRawExpansion t n) word from dif_pos (show n < 40 by omega)]
    exact wordTrace.2

end Crypto.AES128CTR.RISCV64
