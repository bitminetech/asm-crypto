import Proofs.AES128CTR.RISCV64ExpandLeaf
import Proofs.AES128CTR.RISCV64RawReplay
import Proofs.AES128CTR.RISCV64ScheduleReplay
import Proofs.AES128CTR.RISCV64CallerData

namespace Crypto.AES128CTR.RISCV64

open Crypto.Poly1305.RISCV64 (PublicFlow)

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.Reference (AES128Key)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave reservedStack savedOffset caller_enter_execution)

structure ExpandPermissions (base : BitVec 64) (s : CPU) : Prop where
  savedRead : ∀ slot ∈ frameSlots, (Access.read (expandStack s + savedOffset 240 slot) .double).permitted s.mem = true
  savedWrite : ∀ slot ∈ frameSlots, (Access.write (expandStack s + savedOffset 240 slot) .double).permitted s.mem = true
  keyRead : ∀ i : Fin 2, (Access.read (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackRead : ∀ off (w : Width), off + w.bytes ≤ 560 → off % w.bytes = 0 →
    (Access.read (expandStack s - 320#64 + BitVec.ofNat 64 off) w).permitted s.mem = true
  stackWrite : ∀ off (w : Width), off + w.bytes ≤ 560 → off % w.bytes = 0 →
    (Access.write (expandStack s - 320#64 + BitVec.ofNat 64 off) w).permitted s.mem = true
  scheduleRead : ∀ r : Fin 11, ∀ i : Fin 8, (Access.read (mixLaneAddress (expandOutputSlot s r) i) .double).permitted s.mem = true
  scheduleWrite : ∀ r : Fin 11, ∀ i : Fin 8, (Access.write (mixLaneAddress (expandOutputSlot s r) i) .double).permitted s.mem = true
  constRead : ∀ i : Fin 10, (Access.read (base + BitVec.ofNat 64 literalsOffset + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true
  direction : ∀ inverse, (Access.read (bitsliceDirectionAddress base inverse) .double).permitted s.mem = true

private theorem local_address (s : CPU) (off : Nat) :
    expandStack s + BitVec.ofNat 64 off = expandStack s - 320#64 + BitVec.ofNat 64 (320 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 320 = 320#64 from rfl, BitVec.sub_add_cancel]

def expandBudget : Nat := 39 + 40 * rawWordBudget + 11 * (20 + bitsliceInstructions.length)

set_option maxRecDepth 8192 in
theorem expand_leaf_fragments_checked :
    checkFragment .expand 0 ((callerEnter 240).map Op.core) = true ∧
      checkFragment .expand 0x1c expandSetup = true ∧
      checkFragment .expand 0x102 ((callerLeave 240).map Op.core) = true := by
  decide +kernel

private theorem copy_word_data (s : CPU) (off : BitVec 64)
    (source : (Access.read (s.reg 9#5 + off) .double).permitted s.mem = true)
    (target : (Access.write (s.reg 2#5 + off) .double).permitted s.mem = true) :
    DataGrants (expandCopyWord off) s := by
  let loaded := (s.advance 4).put 5#5 (s.mem.read64 (s.reg 9#5 + off))
  have pointer : loaded.reg 2#5 = s.reg 2#5 := by simp (config := {decide := true}) [loaded, Crypto.RISCV64.reg_put]
  refine ⟨?_, ?_, True.intro⟩
  · change ([Access.read (s.reg 9#5 + off) .double]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using source
  · change ([Access.write (loaded.reg 2#5 + off) .double]).all (Access.permitted s.mem) = true
    simpa only [List.all_cons, List.all_nil, Bool.and_true, pointer] using target

private theorem setup_data (s : CPU)
    (reads : ∀ i : Fin 2, (Access.read (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (writes : ∀ i : Fin 2, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    DataGrants expandSetup s := by
  let args := runDecoded expandArguments s
  let beforeHigh := runDecoded (expandCopyWord 0) args
  have argsShape : args = ((s.advance 4).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5) := expand_arguments_effect s
  have input : args.reg 9#5 = s.reg 10#5 := by rw [argsShape]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have stack : args.reg 2#5 = s.reg 2#5 := by rw [argsShape]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have mem : args.mem = s.mem := by rw [argsShape]; rfl
  have highInput : beforeHigh.reg 9#5 = s.reg 10#5 := by
    rw [show beforeHigh = _ from expand_copy_effect args 0]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_write, if_false] using input
  have highStack : beforeHigh.reg 2#5 = s.reg 2#5 := by
    rw [show beforeHigh = _ from expand_copy_effect args 0]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_write, if_false] using stack
  unfold expandSetup
  rw [data_grants_append, data_grants_append, data_grants_append, run_append, run_append]
  refine ⟨⟨⟨DataGrants.no_memory _ _ (by decide +kernel), copy_word_data args 0 ?_ ?_⟩,
    copy_word_data beforeHigh 8 ?_ ?_⟩, DataGrants.no_memory _ _ (by decide +kernel)⟩
  · rw [input, mem]; exact reads 0
  · rw [stack, mem]; exact writes 0
  · rw [highInput]
    apply run_permitted_after
    rw [mem]
    exact reads 1
  · rw [highStack]
    apply run_permitted_after
    rw [mem]
    exact writes 1

private theorem reset_effect (s : CPU) :
    runDecoded [scheduleReset] s = (s.advance 2).put 19#5 0#64 := by
  change (s.advance 2).put 19#5 (s.reg 0#5 + 0#64) = _
  rw [BitVec.add_zero, show s.reg 0#5 = 0#64 from rfl]

private theorem reset_step (s : CPU) : runDecoded [scheduleReset] s = scheduleReset.step s := rfl

private def expandPrepareEvents (s : CPU) : List (List Access) :=
  observations ((callerEnter 240).map Op.core) s ++ observations expandSetup (expandEnter s)

private def expandScheduleEvents (s : CPU) : List (List Access) :=
  observations [scheduleReset] s ++ scheduleEvents (scheduleReset.step s) 11

private def expandBodyEvents (s : CPU) : List (List Access) :=
  (expandPrepareEvents s ++ rawExpansionEvents (expandPrepare s) 40) ++ expandScheduleEvents (executeExpandRaw s)

def expandEvents (s : CPU) : List (List Access) :=
  expandBodyEvents s ++ observations ((callerLeave 240).map Op.core) (executeExpandBody s)

attribute [local irreducible] runDecoded expandEnter expandPrepare executeExpandRaw runScheduleRounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private theorem expand_prepare_native (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0)
    (perms : ExpandPermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (expandPrepareEvents s) (expandPrepare s) ∧ (expandPrepareEvents s).length = 23 := by
  let opened := expandEnter s
  have saved := fragment_observed expand_leaf_fragments_checked.1
    (pc.trans (expand_at base _)) code entry (caller_enter_data s 240 perms.savedWrite)
  rw [run_core] at saved
  have openedRun : CtrNativeRun base s (observations ((callerEnter 240).map Op.core) s) opened := by simpa only [opened, expandEnter] using saved
  obtain ⟨regs, cursor, _⟩ := caller_enter_execution s 240
  have position : opened.pc = s.pc + 28#64 := by simpa only [opened, expandEnter] using cursor
  have atSetup : opened.pc = expandPC base 0x1c :=
    position.trans ((congrArg (· + 28#64) pc).trans (expand_pc_plus base 0 28))
  have registerFile : opened.regs = (s.put 2#5 (expandStack s)).regs := by
    simpa only [opened, expandEnter, expandStack] using regs
  have kept (r : Crypto.RISCV64.Reg) : opened.reg r = (s.put 2#5 (expandStack s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [registerFile]
  have key : opened.reg 10#5 = s.reg 10#5 := by rw [kept]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have stack : opened.reg 2#5 = expandStack s := by rw [kept]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have read (i : Fin 2) : (Access.read (opened.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted opened.mem = true := by
    rw [key]; exact openedRun.permitted_after _ (perms.keyRead i)
  have write (i : Fin 2) : (Access.write (opened.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted opened.mem = true := by
    rw [stack, local_address]
    exact openedRun.permitted_after _ (perms.stackWrite _ .double (by change 320 + 8 * i.val + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
  have back := fragment_observed expand_leaf_fragments_checked.2.1
    (atSetup.trans (expand_at base _)) (openedRun.keeps_code code) (openedRun.keeps_exec entry) (setup_data opened read write)
  have initialized : CtrNativeRun base opened (observations expandSetup opened) (expandPrepare s) := by
    simpa only [expandPrepare, opened] using back
  exact ⟨openedRun.append initialized, by simp only [expandPrepareEvents, List.length_append, observations_length]; decide +kernel⟩

private theorem raw_permissions (base : BitVec 64) (s t : CPU) {events : List (List Access)}
    (front : CtrNativeRun base s events t) (perms : ExpandPermissions base s)
    (stack : t.reg 2#5 = expandStack s) (table : t.reg 20#5 = base + BitVec.ofNat 64 literalsOffset) :
    RawExpansionPermissions base t := by
  have workspace : SubWordPermissions base t := by
    constructor <;> intro i
    · rw [stack]
      exact front.permitted_after _ (perms.stackRead _ .double (by change 8 * i.val + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
    · rw [stack]
      exact front.permitted_after _ (perms.stackWrite _ .double (by change 8 * i.val + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
    · unfold mixLaneAddress subWordBuffer
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add, local_address]
      exact front.permitted_after _ (perms.stackRead _ .double (by change 320 + (176 + 8 * i.val) + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
    · unfold mixLaneAddress subWordBuffer
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add, local_address]
      exact front.permitted_after _ (perms.stackWrite _ .double (by change 320 + (176 + 8 * i.val) + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
    · exact front.permitted_after _ (perms.direction i)
  refine ⟨?_, ?_, workspace, ?_, ?_, ?_⟩
  · intro i; rw [rawWordAddress, stack, local_address]
    exact front.permitted_after _ (perms.stackRead _ .word (by change 320 + 4 * i.val + 4 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
  · intro i; rw [rawWordAddress, stack, local_address]
    exact front.permitted_after _ (perms.stackWrite _ .word (by change 320 + 4 * i.val + 4 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
  · rw [subWordBuffer, stack, local_address s 176]
    exact front.permitted_after _ (perms.stackRead _ .word (by decide) (by decide))
  · rw [subWordBuffer, stack, local_address s 176]
    exact front.permitted_after _ (perms.stackWrite _ .word (by decide) (by decide))
  · intro i; rw [table]; exact front.permitted_after _ (perms.constRead i)

private theorem schedule_permissions (base : BitVec 64) (s t : CPU) {events : List (List Access)}
    (front : CtrNativeRun base s events t) (perms : ExpandPermissions base s)
    (stack : t.reg 2#5 = expandStack s) (key : t.reg 18#5 = s.reg 11#5) : SchedulePermissions base t := by
  have slots (r : Fin 11) : expandedSlotAddress t r = expandOutputSlot s r := by rw [expandedSlotAddress, expandOutputSlot, key]
  have scratch (i : Fin 2) : leafStack t + BitVec.ofNat 64 (8 * i.val) =
      expandStack s - 320#64 + BitVec.ofNat 64 (304 + 8 * i.val) := by
    rw [leafStack, stack, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  constructor
  · intro n w
    rw [stack, local_address]
    exact front.permitted_after _ (perms.stackRead _ .double
      (by change 320 + (16 * n.val + 8 * w.val) + 8 ≤ 560; have := n.isLt; have := w.isLt; omega) (by simp [Width.bytes] <;> omega))
  · intro r i; rw [slots]; exact front.permitted_after _ (perms.scheduleRead r i)
  · intro r i; rw [slots]; exact front.permitted_after _ (perms.scheduleWrite r i)
  · intro i; rw [scratch]
    exact front.permitted_after _ (perms.stackRead _ .double (by change 304 + 8 * i.val + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
  · intro i; rw [scratch]
    exact front.permitted_after _ (perms.stackWrite _ .double (by change 304 + 8 * i.val + 8 ≤ 560; have := i.isLt; omega) (by simp [Width.bytes] <;> omega))
  · exact front.permitted_after _ (perms.direction false)

set_option maxRecDepth 8192 in
private theorem finish_schedule_native (base : BitVec 64) (s words : CPU) {earlier : List (List Access)}
    (pc : words.pc = expandPC base 0xb8) (sp : words.reg 2#5 = expandStack s) (key : words.reg 18#5 = s.reg 11#5)
    (aligned : base.toNat % 2 = 0) (front : CtrNativeRun base s earlier words)
    (apart : ScheduleDisjoint (scheduleReset.step words))
    (slots : ∀ i : Fin 11, ScheduleBitsliceAccess (runScheduleRounds (scheduleReset.step words) i.val))
    (perms : ExpandPermissions base s) (code : CtrCodeLoaded base words.mem) (entry : CodeExecutable base words) :
    CtrNativeRun base words (expandScheduleEvents words) (runScheduleRounds (scheduleReset.step words) 11) ∧
      (expandScheduleEvents words).length ≤ 1 + 11 * (20 + bitsliceInstructions.length) := by
  let ready := scheduleReset.step words
  have reset := fragment_observed schedule_fragments_checked.1 (pc.trans (expand_at base _))
    code entry (DataGrants.no_memory _ _ (by decide +kernel))
  rw [reset_step] at reset
  have formula : ready = (words.advance 2).put 19#5 0#64 := (reset_step words).symm.trans (reset_effect words)
  have cursor : ready.pc = expandPC base 0xba := by
    rw [formula, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, expand_pc_plus base 0xb8 2]
  have index : ready.reg 19#5 = 0#64 := by rw [formula]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have stack : ready.reg 2#5 = expandStack s := by
    rw [formula]; simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using sp
  have output : ready.reg 18#5 = s.reg 11#5 := by
    rw [formula]; simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using key
  obtain ⟨back, tailSize⟩ := schedule_loop_observed base ready cursor aligned index slots apart
    (schedule_permissions base s ready (front.append reset) perms stack output)
    (reset.keeps_code code) (reset.keeps_exec entry) 11 (by decide)
  refine ⟨reset.append back, ?_⟩
  simp only [expandScheduleEvents, List.length_append, observations_length, List.length_singleton]
  change 1 + (scheduleEvents ready 11).length ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem expand_body_native (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (aligned : base.toNat % 2 = 0) (access : ExpandBodyAccess s) (perms : ExpandPermissions base s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (expandBodyEvents s) (executeExpandBody s) ∧
      (expandBodyEvents s).length ≤ 24 + 40 * rawWordBudget + 11 * (20 + bitsliceInstructions.length) := by
  let opened := expandPrepare s
  let words := executeExpandRaw s
  obtain ⟨front, headSize⟩ := expand_prepare_native base s pc perms code entry
  obtain ⟨_, schedule, index, table, stack, _, cursor⟩ := expand_prepare_effect base s pc
  have initial := expand_prepared_words base s key pc access.key encoded
  have allowed := raw_permissions base s opened front perms stack table
  obtain ⟨body, bodySize⟩ := raw_expansion_observed base opened key cursor aligned index initial access.constants allowed
    (front.keeps_code code) (front.keeps_exec entry) 40 (by decide) access.raw
  have raw := raw_expansion_effect base opened key 40 (by decide) cursor aligned index initial access.constants access.raw
  have ran : CtrNativeRun base opened (rawExpansionEvents opened 40) words := by simpa only [opened, words, executeExpandRaw] using body
  have through := front.append ran
  have after : words.pc = expandPC base 0xb8 := by simpa only [words, executeExpandRaw, opened] using raw.pc
  have sameStack : words.reg 2#5 = expandStack s := by simpa only [words, executeExpandRaw, opened] using raw.stack.trans stack
  have sameSchedule : words.reg 18#5 = s.reg 11#5 := by simpa only [words, executeExpandRaw, opened] using raw.schedule.trans schedule
  obtain ⟨packed, tailSize⟩ := finish_schedule_native base s words after sameStack sameSchedule aligned through
    access.apart access.slots perms (through.keeps_code code) (through.keeps_exec entry)
  have finish : CtrNativeRun base words (expandScheduleEvents words) (executeExpandBody s) := by
    simpa only [executeExpandBody, expandScheduleStart, words] using packed
  refine ⟨through.append finish, ?_⟩
  simp only [expandBodyEvents, List.length_append, headSize]
  change 23 + (rawExpansionEvents opened 40).length + (expandScheduleEvents words).length ≤ _
  omega

attribute [local irreducible] executeExpandBody

set_option maxRecDepth 8192 in
theorem expand_leaf_observed (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (aligned : base.toNat % 2 = 0) (access : ExpandLeafAccess s) (perms : ExpandPermissions base s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (expandEvents s) (executeExpand s) ∧ (expandEvents s).length ≤ expandBudget := by
  obtain ⟨front, headSize⟩ := expand_body_native base s key pc aligned access.body perms encoded code entry
  have effect := expand_body_effect base s key pc aligned access.body encoded
  have granted (slot : FrameSlot) (hit : slot ∈ frameSlots) :
      (Access.read ((executeExpandBody s).reg 2#5 + savedOffset 240 slot) .double).permitted (executeExpandBody s).mem = true := by
    rw [effect.stack]; exact front.permitted_after _ (perms.savedRead slot hit)
  have back := fragment_observed expand_leaf_fragments_checked.2.2 (effect.pc.trans (expand_at base _))
    (front.keeps_code code) (front.keeps_exec entry) (caller_leave_data _ 240 granted)
  rw [run_core] at back
  refine ⟨front.append back, ?_⟩
  simp only [expandEvents, expandBudget, List.length_append, observations_length,
    show ((callerLeave 240).map Op.core).length = 15 by decide +kernel]
  omega

theorem expand_leaf_native (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (aligned : base.toNat % 2 = 0) (access : ExpandLeafAccess s) (perms : ExpandPermissions base s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeExpand s) ∧ events.length ≤ expandBudget :=
  ⟨_, expand_leaf_observed base s key pc aligned access perms encoded code entry⟩

def expandCallPublicRegisters : List Reg := [0#5, 2#5, 10#5, 11#5]

set_option maxRecDepth 8192 in
private theorem expand_prepare_public {s t : CPU} (same : PublicFlow expandCallPublicRegisters s t) :
    expandPrepareEvents s = expandPrepareEvents t ∧ PublicFlow expansionPublicRegisters (expandPrepare s) (expandPrepare t) := by
  have saved := public_fragment (ops := (callerEnter 240).map Op.core) (selected := expandCallPublicRegisters) (by decide +kernel) same
  have opened := saved.2
  rw [run_core, run_core] at opened
  have entered : PublicFlow expandCallPublicRegisters (expandEnter s) (expandEnter t) := by
    unfold expandEnter
    exact opened
  have prepare := public_fragment (ops := expandSetup) (selected := expansionPublicRegisters) (by decide +kernel) entered
  have prepared : PublicFlow expansionPublicRegisters (expandPrepare s) (expandPrepare t) := by
    unfold expandPrepare
    exact prepare.2
  exact ⟨congrArg₂ List.append saved.1 prepare.1, prepared⟩

set_option maxRecDepth 8192 in
private theorem expand_epilogue_public {s t : CPU} (samePC : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations ((callerLeave 240).map Op.core) s = observations ((callerLeave 240).map Op.core) t := by
  let prefixCode := ((callerLeave 240).map Op.core).take 14
  let ret : Op := .core (Crypto.Poly1305.RISCV64.scalar .ret 2)
  have leaves : (callerLeave 240).map Op.core = prefixCode ++ [ret] := by decide +kernel
  have flow : PublicFlow [2#5] s t := ⟨samePC, fun r h => List.mem_singleton.mp h ▸ stack⟩
  rw [leaves]
  exact public_final_fetch (by decide +kernel) flow (fun _ => rfl)

set_option maxRecDepth 8192 in
theorem expand_public_trace (base : BitVec 64) {s t : CPU} (same : PublicFlow expandCallPublicRegisters s t)
    (pc : s.pc = expandPC base 0) (aligned : base.toNat % 2 = 0) (keyS keyT : AES128Key)
    (a : ExpandBodyAccess s) (b : ExpandBodyAccess t)
    (encodedS : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = keyS[i].toBitVec)
    (encodedT : ∀ i : Fin 16, t.mem.read8 (t.reg 10#5 + BitVec.ofNat 64 i.val) = keyT[i].toBitVec) :
    expandEvents s = expandEvents t := by
  have pcT := same.pc.symm.trans pc
  have setup := expand_prepare_public same
  obtain ⟨_, _, index, _, _, _, next⟩ := expand_prepare_effect base s pc
  have initial := expand_prepared_words base s keyS pc a.key encodedS
  have raw := raw_expansion_public_trace base keyS setup.2 next aligned index initial a.constants 40 (by decide) a.raw b.raw
  have words : PublicFlow expansionPublicRegisters (executeExpandRaw s) (executeExpandRaw t) := by
    simpa only [executeExpandRaw] using raw.2
  have reset := public_fragment (ops := [scheduleReset]) (selected := schedulePublicRegisters) (by decide +kernel) words
  have ready : PublicFlow schedulePublicRegisters (expandScheduleStart s) (expandScheduleStart t) := by
    simpa only [expandScheduleStart, reset_step] using reset.2
  have position : (executeExpandRaw s).pc = expandPC base 0xb8 := by
    unfold executeExpandRaw
    exact (raw_expansion_effect base (expandPrepare s) keyS 40 (by decide) next aligned index initial a.constants a.raw).pc
  have formula := (reset_step (executeExpandRaw s)).symm.trans (reset_effect (executeExpandRaw s))
  have cursor : (expandScheduleStart s).pc = expandPC base 0xba := by
    unfold expandScheduleStart
    rw [formula, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, position, expand_pc_plus base 0xb8 2]
  have zero : (expandScheduleStart s).reg 19#5 = 0#64 := by
    unfold expandScheduleStart
    rw [formula]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have schedule := schedule_public_trace base ready cursor aligned zero a.slots b.slots a.apart 11 (by decide)
  have outS := expand_body_effect base s keyS pc aligned a encodedS
  have outT := expand_body_effect base t keyT pcT aligned b encodedT
  have stack : (executeExpandBody s).reg 2#5 = (executeExpandBody t).reg 2#5 := by
    rw [outS.stack, outT.stack, expandStack, expandStack]
    unfold Crypto.Poly1305.RISCV64.reservedStack
    rw [same.regs 2#5 (by simp [expandCallPublicRegisters])]
  have last := expand_epilogue_public (outS.pc.trans outT.pc.symm) stack
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append setup.1 raw.1)
    (congrArg₂ List.append reset.1 schedule.1)) last

end Crypto.AES128CTR.RISCV64
