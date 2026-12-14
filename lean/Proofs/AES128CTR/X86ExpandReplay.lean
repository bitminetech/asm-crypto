import Proofs.AES128CTR.X86ExpandLeaf
import Proofs.AES128CTR.X86RawReplay
import Proofs.AES128CTR.X86ScheduleReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots returnCode)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state DataPermitted
  pushData popData push_observations return_observations dataEvents_append data_grants_of_events readWord writeWord)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.X86_64 (DataByte)

set_option maxRecDepth 8192 in
theorem expand_leaf_fragments_checked :
    checkFragment .expand 0 (callerEnter 248#64 7) = true ∧
    checkFragment .expand 0x11 expandSetup = true ∧
    checkFragment .expand 0x161 (returnCode 248#64 7) = true := by
  decide +kernel

structure ExpandPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  stackRead : ∀ n width, n + width ≤ 664 →
    DataPermitted a ⟨false, expandStack s - 360#64 + BitVec.ofNat 64 n, width⟩
  stackWrite : ∀ n width, n + width ≤ 656 →
    DataPermitted a ⟨true, expandStack s - 360#64 + BitVec.ofNat 64 n, width⟩
  keyRead : ∀ n, n + 8 ≤ 16 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 n, 8⟩
  outputRead : ∀ n, n + 8 ≤ 704 → DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 n, 8⟩
  outputWrite : ∀ n, n + 8 ≤ 704 → DataPermitted a ⟨true, s.regs.get .rsi + BitVec.ofNat 64 n, 8⟩
  transpose : TransposePermissions base a
  bitReadOnly : ∀ ph : Fin 3, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩ p → ¬a.writable p
  byteReadOnly : ∀ i : Fin 12, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p → ¬a.writable p
  direction : ∀ inverse, DataPermitted a ⟨false, bitsliceDirectionAddress base inverse, 8⟩
  constants : ∀ i : Fin 10, DataPermitted a ⟨false, base + BitVec.ofNat 64 roundConstantOffset + BitVec.ofNat 64 i.val, 1⟩

private theorem expand_enter_data (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (perms : ExpandPermissions base a s) : DataGrants a (callerEnter 248#64 7) s := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events
  · rw [callerEnter, dataEvents_append, push_observations _ _ live]
    rfl
  · intro ev found
    change ev ∈ pushData saveSlots (s.regs.get .rsp) at found
    have addresses : pushData saveSlots (s.regs.get .rsp) =
        ([648, 640, 632, 624, 616, 608] : List (Fin 656)).map
          (fun i => writeWord (expandStack s - 360#64 + BitVec.ofNat 64 i.val)) := by
      simp [pushData, saveSlots, expandStack, callerStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [addresses] at found
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp found
    apply perms.stackWrite
    simp at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem expand_leave_data (base : Val) (a : Authority) (s ready : Cpu) (live : ready.ms = none)
    (sp : ready.regs.get .rsp = expandStack s) (perms : ExpandPermissions base a s) :
    DataGrants a (returnCode 248#64 7) ready := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events (return_observations _ _ _ live)
  intro ev found
  have addresses : popData returnSlots (ready.regs.get .rsp + 248#64) =
      ([608, 616, 624, 632, 640, 648, 656] : List (Fin 664)).map
        (fun i => readWord (expandStack s - 360#64 + BitVec.ofNat 64 i.val)) := by
    simp [sp, popData, returnSlots, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [addresses] at found
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp found
  apply perms.stackRead
  simp at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem expand_stack_offset (s : Cpu) (n : Nat) :
    expandStack s + BitVec.ofNat 64 n = expandStack s - 360#64 + BitVec.ofNat 64 (360 + n) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 360 = 360#64 from rfl, BitVec.sub_add_cancel]

def expandPrepareEvents (s : Cpu) : List Crypto.X86_64.Event :=
  observations (callerEnter 248#64 7) s ++ observations expandSetup (execute (callerEnter 248#64 7) s)

def expandPackingEvents (raw : Cpu) : List Crypto.X86_64.Event :=
  observations [scheduleIndexReset] raw ++ scheduleLoopEvents (step scheduleIndexReset raw) 11

def expandBodyEvents (s : Cpu) : List Crypto.X86_64.Event :=
  (expandPrepareEvents s ++ rawExpansionEvents (expandPrepare s) 40) ++ expandPackingEvents (expandedWords s)

def expandEvents (s : Cpu) : List Crypto.X86_64.Event :=
  expandBodyEvents s ++ observations (returnCode 248#64 7) (executeExpandBody s)

set_option maxRecDepth 8192 in
private theorem expand_prepare_native (base : Val) (a : Authority) (s : Cpu)
    (pc : s.rip = expandPC base 0) (live : s.ms = none) (perms : ExpandPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (expandPrepareEvents s) (expandPrepare s) ∧ (expandPrepareEvents s).length = 15 := by
  let opened := execute (callerEnter 248#64 7) s
  have entered : opened = _ := caller_enter_execution s 248#64 7 live
  obtain ⟨status, cursor, regs, _⟩ := entered_caller_state s 248#64 7
  have active : opened.ms = none := (congrArg Cpu.ms entered).trans (status.trans live)
  have next : opened.rip = expandPC base 0x11 := by
    rw [entered, cursor, pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have sp : opened.regs.get .rsp = expandStack s := by rw [entered, regs, Regs.get_set_same]; rfl
  have key : opened.regs.get .rdi = s.regs.get .rdi := by
    rw [entered, regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
  have began := fragment_observed expand_leaf_fragments_checked.1
    (pc.trans (expand_at base _)) code entry (expand_enter_data base a s live perms) active
  have grants := expand_setup_data a opened active
    (fun b => by
      rw [key]
      cases b
      · exact perms.keyRead 0 (by decide)
      · exact perms.keyRead 8 (by decide))
    (fun b => by rw [sp]; cases b
                 · change DataPermitted a ⟨true, expandStack s + 0#64, 8⟩
                   rw [show 0#64 = BitVec.ofNat 64 0 from rfl, expand_stack_offset]
                   exact perms.stackWrite 360 8 (by decide)
                 · change DataPermitted a ⟨true, expandStack s + 8#64, 8⟩
                   rw [show 8#64 = BitVec.ofNat 64 8 from rfl, expand_stack_offset]
                   exact perms.stackWrite 368 8 (by decide))
  have copied := fragment_observed expand_leaf_fragments_checked.2.1
    (next.trans (expand_at base _)) (began.keeps_code entry code) entry grants
    (expand_prepare_effect base s live pc).2.2.2.2.2.2.2
  refine ⟨began.append copied, ?_⟩
  simp only [expandPrepareEvents, List.length_append, observations_length]
  decide +kernel

private theorem raw_permissions (base : Val) (a : Authority) (s ready : Cpu)
    (sp : ready.regs.get .rsp = expandStack s)
    (rcon : ready.regs.get .r13 = base + BitVec.ofNat 64 roundConstantOffset)
    (perms : ExpandPermissions base a s) : RawExpansionPermissions base a ready := by
  have raw (i : Nat) : rawWordAddress ready i = expandStack s - 360#64 + BitVec.ofNat 64 (360 + 4 * i) := by
    rw [rawWordAddress, sp, expand_stack_offset]
  have sub (i : Nat) : subWordBuffer ready + BitVec.ofNat 64 i =
      expandStack s - 360#64 + BitVec.ofNat 64 (536 + i) := by
    rw [subWordBuffer, sp, BitVec.add_assoc,
      ← show BitVec.ofNat 64 176 = 176#64 from rfl, ← BitVec.ofNat_add, expand_stack_offset]
    rw [← Nat.add_assoc]
  have word : subWordBuffer ready = expandStack s - 360#64 + BitVec.ofNat 64 536 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using sub 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [raw]; exact perms.stackRead _ 4 (by have := i.isLt; omega)
  · intro i; rw [raw]; exact perms.stackWrite _ 4 (by have := i.isLt; omega)
  · refine ⟨?_, ?_, ?_, ?_, perms.transpose, perms.bitReadOnly, perms.byteReadOnly, perms.direction⟩
    · intro n fit; rw [sp]; exact perms.stackRead n 8 (by omega)
    · intro n fit; rw [sp]; exact perms.stackWrite n 8 (by omega)
    · intro n fit; rw [sub]; exact perms.stackRead _ 8 (by omega)
    · intro n fit; rw [sub]; exact perms.stackWrite _ 8 (by omega)
  · rw [word]; exact perms.stackRead 536 4 (by decide)
  · rw [word]; exact perms.stackWrite 536 4 (by decide)
  · intro i; rw [rcon]; exact perms.constants i

private theorem packing_permissions (base : Val) (a : Authority) (s ready : Cpu)
    (sp : ready.regs.get .rsp = expandStack s) (ptr : ready.regs.get .rbp = s.regs.get .rsi)
    (perms : ExpandPermissions base a s) : SchedulePackingPermissions base a ready := by
  have nearby : expandStack s - 40#64 = expandStack s - 360#64 + BitVec.ofNat 64 320 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, perms.transpose, perms.bitReadOnly, perms.byteReadOnly, perms.direction false⟩
  · intro n fit; rw [sp, expand_stack_offset]; exact perms.stackRead _ 8 (by omega)
  · intro i; rw [sp, nearby, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact perms.stackRead _ 8 (by have := i.isLt; omega)
  · intro i; rw [sp, nearby, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact perms.stackWrite _ 8 (by have := i.isLt; omega)
  · intro n fit; rw [ptr]; exact perms.outputRead n fit
  · intro n fit; rw [ptr]; exact perms.outputWrite n fit

attribute [local irreducible] runRawExpansion runScheduleRounds

set_option maxRecDepth 8192 in
private theorem expand_packing_native (base : Val) (a : Authority) (s raw : Cpu) (live : raw.ms = none)
    (pc : raw.rip = expandPC base 0x110) (sp : raw.regs.get .rsp = expandStack s)
    (ptr : raw.regs.get .rbp = s.regs.get .rsi)
    (rounds : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds (step scheduleIndexReset raw) i.val))
    (apart : ScheduleDisjoint (step scheduleIndexReset raw))
    (perms : ExpandPermissions base a s) (code : CtrCodeLoaded base raw) (entry : CtrCodeAuthority base a) :
    let out := runScheduleRounds (step scheduleIndexReset raw) 11
    CtrNativeRun base a raw (expandPackingEvents raw) out ∧ (expandPackingEvents raw).length ≤ 1 + 387 * 11 ∧
      out.rip = expandPC base 0x161 ∧ out.ms = none ∧ out.regs.get .rsp = expandStack s := by
  let start := step scheduleIndexReset raw
  obtain ⟨reg, _, cursor, active⟩ := schedule_reset_effect raw live
  have next : start.rip = expandPC base 0x113 := by
    change (step scheduleIndexReset raw).rip = _
    rw [cursor, pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have count : start.regs.get .r12 = 0#64 := by
    change (step scheduleIndexReset raw).regs.get .r12 = _
    rw [reg, Regs.get_set_same]
  have keep (r : GPR) (apart : r ≠ .r12) : start.regs.get r = raw.regs.get r := by
    change (step scheduleIndexReset raw).regs.get r = _
    rw [reg, Regs.get_set_ne _ _ _ _ apart.symm]
  have startSP := (keep .rsp (by decide)).trans sp
  have args : DataGrants a [scheduleIndexReset] raw := ⟨⟨[], rfl, by simp⟩, True.intro⟩
  have began := fragment_observed schedule_fragments_checked.1
    (pc.trans (expand_at base _)) code entry args active
  have rights := packing_permissions base a s start startSP ((keep .rbp (by decide)).trans ptr) perms
  obtain ⟨packed, tailSize⟩ := schedule_loop_observed base a start 11 (by decide) active next count rounds apart
    rights (began.keeps_code entry code) entry
  have body := schedule_loop_effect base start 11 (by decide) next active count rounds apart
  exact ⟨began.append packed, by
    simp only [expandPackingEvents, List.length_append, observations_length, List.length_singleton]
    exact Nat.add_le_add_left tailSize 1, body.pc, body.live, body.stack.trans startSP⟩

def expandBudget : Nat := 24 + 40 * (22 + subWordBudget) + 387 * 11

set_option maxRecDepth 8192 in
private theorem expand_body_native (base : Val) (a : Authority) (s : Cpu) (key : AES128Key)
    (live : s.ms = none) (pc : s.rip = expandPC base 0) (access : ExpandBodyAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (perms : ExpandPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    let out := executeExpandBody s
    CtrNativeRun base a s (expandBodyEvents s) out ∧ (expandBodyEvents s).length ≤ 16 + 40 * (22 + subWordBudget) + 387 * 11 ∧
      out.rip = expandPC base 0x161 ∧ out.ms = none ∧ out.regs.get .rsp = expandStack s := by
  let prepared := expandPrepare s
  obtain ⟨_, output, count, rcon, sp, _, cursor, active⟩ := expand_prepare_effect base s live pc
  obtain ⟨copied, headSize⟩ := expand_prepare_native base a s pc live perms code entry
  have initial := expand_prepared_words base s key live pc access.input encoded
  have rights := raw_permissions base a s prepared sp rcon perms
  obtain ⟨expanded, rawSize⟩ := raw_expansion_observed base a prepared key 40 (by decide) cursor active count initial
    access.constants access.raw rights (copied.keeps_code entry code) entry
  have front := copied.append expanded
  have raw := raw_expansion_effect base prepared key 40 (by decide) cursor active count initial access.constants access.raw
  have atPack : (expandedWords s).rip = expandPC base 0x110 := raw.pc
  have packingLive : (expandedWords s).ms = none := raw.running
  have packingSP : (expandedWords s).regs.get .rsp = expandStack s := raw.stack.trans sp
  have packingPtr : (expandedWords s).regs.get .rbp = s.regs.get .rsi := raw.schedule.trans output
  have rounds := access.rounds
  have apart := access.packing
  have codeReady : CtrCodeLoaded base (expandedWords s) := front.keeps_code entry code
  have traced : CtrNativeRun base a s (expandPrepareEvents s ++ rawExpansionEvents (expandPrepare s) 40) (expandedWords s) := front
  simp only [executeExpandBody, expandScheduleStart, expandBodyEvents] at rounds apart ⊢
  generalize expandedWords s = words at atPack packingLive packingSP packingPtr rounds apart codeReady traced ⊢
  obtain ⟨packed, tailSize, closingPC, closingLive, closingSP⟩ := expand_packing_native base a s words
    packingLive atPack packingSP packingPtr rounds apart perms codeReady entry
  change (rawExpansionEvents (expandPrepare s) 40).length ≤ _ at rawSize
  exact ⟨traced.append packed, by simp only [List.length_append, headSize]; omega, closingPC, closingLive, closingSP⟩

private theorem expand_return_native (base : Val) (a : Authority) (s out : Cpu)
    (live : out.ms = none) (pc : out.rip = expandPC base 0x161) (sp : out.regs.get .rsp = expandStack s)
    (ret : (execute (returnCode 248#64 7) out).ms = none)
    (perms : ExpandPermissions base a s) (code : CtrCodeLoaded base out) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a out (observations (returnCode 248#64 7) out) (execute (returnCode 248#64 7) out) :=
  fragment_observed expand_leaf_fragments_checked.2.2 (pc.trans (expand_at base _)) code entry
    (expand_leave_data base a s out live sp perms) ret

set_option maxRecDepth 8192 in
theorem expand_observed (base : Val) (a : Authority) (s : Cpu) (key : AES128Key)
    (live : s.ms = none) (pc : s.rip = expandPC base 0)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) (access : ExpandLeafAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (perms : ExpandPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (expandEvents s) (executeExpand s) ∧ (expandEvents s).length ≤ expandBudget := by
  obtain ⟨body, headSize, cursor, active, stack⟩ := expand_body_native base a s key live pc access.work encoded perms code entry
  have ret : (execute (returnCode 248#64 7) (executeExpandBody s)).ms = none :=
    (expand_leaf_effect base s key live pc link access encoded).2.2.2.1
  have returned := expand_return_native base a s (executeExpandBody s) active cursor stack
    ret perms (body.keeps_code entry code) entry
  refine ⟨by simpa only [expandEvents, executeExpand] using body.append returned, ?_⟩
  simp only [expandEvents, expandBudget, List.length_append, observations_length, show (returnCode 248#64 7).length = 8 from rfl]
  omega

theorem expand_native (base : Val) (a : Authority) (s : Cpu) (key : AES128Key)
    (live : s.ms = none) (pc : s.rip = expandPC base 0)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) (access : ExpandLeafAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (perms : ExpandPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeExpand s) ∧ events.length ≤ expandBudget :=
  ⟨_, expand_observed base a s key live pc link access encoded perms code entry⟩

def expandPublicRegisters : List GPR := [.rsp, .rdi, .rsi]

set_option maxRecDepth 8192 in
private theorem expand_prepare_public (base : Val) {s t : Cpu} (same : PublicRegisters expandPublicRegisters s t)
    (pc : s.rip = expandPC base 0) (liveS : s.ms = none) (liveT : t.ms = none) :
    expandPrepareEvents s = expandPrepareEvents t := by
  let openedS := execute (callerEnter 248#64 7) s
  let openedT := execute (callerEnter 248#64 7) t
  have stack := same.values .rsp (by simp [expandPublicRegisters])
  have buffer := same.values .rdi (by simp [expandPublicRegisters])
  have head := caller_enter_public 248#64 7 same.pc stack liveS liveT
  have openS : openedS = _ := caller_enter_execution s 248#64 7 liveS
  have openT : openedT = _ := caller_enter_execution t 248#64 7 liveT
  obtain ⟨runningS, locS, regsS, _⟩ := entered_caller_state s 248#64 7
  obtain ⟨runningT, locT, regsT, _⟩ := entered_caller_state t 248#64 7
  have entryS : openedS.ms = none := (congrArg Cpu.ms openS).trans (runningS.trans liveS)
  have entryT : openedT.ms = none := (congrArg Cpu.ms openT).trans (runningT.trans liveT)
  have entered : openedS.rip = openedT.rip := by rw [openS, openT, locS, locT, same.pc]
  have sp : openedS.regs.get .rsp = openedT.regs.get .rsp := by
    rw [openS, openT, regsS, regsT, Regs.get_set_same, Regs.get_set_same]
    simp only [Crypto.Poly1305.X86_64.callerStack, stack]
  have ptr : openedS.regs.get .rdi = openedT.regs.get .rdi := by
    rw [openS, openT, regsS, regsT,
      Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ GPR.rdi), Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ GPR.rdi)]
    exact buffer
  have moves (u : Cpu) (live : u.ms = none) :
      (execute expandMoveArgs u).ms = none ∧ (execute expandMoveArgs u).regs.get .rsp = u.regs.get .rsp ∧
      (execute expandMoveArgs u).regs.get .rbx = u.regs.get .rdi := by
    change let out := step (move .rbp .rsi) (step (move .rbx .rdi) u)
      out.ms = none ∧ out.regs.get .rsp = u.regs.get .rsp ∧ out.regs.get .rbx = u.regs.get .rdi
    dsimp only
    rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
    simp (config := {decide := true}) only [live, Regs.get_set_ne, Regs.get_set_same, and_self]
  obtain ⟨moveS, spS, keyS⟩ := moves openedS entryS
  obtain ⟨moveT, spT, keyT⟩ := moves openedT entryT
  obtain ⟨moveTrace, afterMove⟩ := public_fragment (known := []) (ops := expandMoveArgs) ⟨entered, by simp⟩
    (by decide +kernel) moveS moveT
  have state : PublicRegisters [.rsp, .rbx] (execute expandMoveArgs openedS) (execute expandMoveArgs openedT) := by
    refine ⟨afterMove.pc, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact spS.trans (sp.trans spT.symm)
    · exact keyS.trans (ptr.trans keyT.symm)
  let load := (expandSetup.drop 2).take 5
  have tailShape : expandSetup = expandMoveArgs ++ (load ++ [expandRoundConstant]) := by decide +kernel
  have goS : (execute expandSetup openedS).ms = none := (expand_prepare_effect base s liveS pc).2.2.2.2.2.2.2
  have goT : (execute expandSetup openedT).ms = none := (expand_prepare_effect base t liveT (same.pc.symm.trans pc)).2.2.2.2.2.2.2
  have loads := public_final_instruction_of_live (ops := load) (last := expandRoundConstant) state
    (by decide +kernel)
    (by rw [← execute_append, ← tailShape]; exact goS)
    (by rw [← execute_append, ← tailShape]; exact goT)
    (fun _ => rfl)
  unfold expandPrepareEvents
  rw [tailShape, observations_append, observations_append]
  exact congrArg₂ List.append head (congrArg₂ List.append moveTrace loads)

private theorem expand_packing_public (base : Val) {s t : Cpu} (pc : s.rip = expandPC base 0x110) (samePC : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (output : s.regs.get .rbp = t.regs.get .rbp)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (a : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds (step scheduleIndexReset s) i.val))
    (b : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds (step scheduleIndexReset t) i.val))
    (apartS : ScheduleDisjoint (step scheduleIndexReset s)) (apartT : ScheduleDisjoint (step scheduleIndexReset t)) :
    expandPackingEvents s = expandPackingEvents t := by
  have reset : observations [scheduleIndexReset] s = observations [scheduleIndexReset] t := by
    change [(s.rip, scheduleIndexReset, [])] = [(t.rip, scheduleIndexReset, [])]
    rw [samePC]
  obtain ⟨regsS, _, nextS, goS⟩ := schedule_reset_effect s liveS
  obtain ⟨regsT, _, nextT, goT⟩ := schedule_reset_effect t liveT
  have next : (step scheduleIndexReset s).rip = expandPC base 0x113 := by
    rw [nextS, pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have zero : (step scheduleIndexReset s).regs.get .r12 = 0#64 := by rw [regsS, Regs.get_set_same]
  have start : PublicRegisters schedulePublicRegisters (step scheduleIndexReset s) (step scheduleIndexReset t) := by
    refine ⟨by rw [nextS, nextT, samePC], ?_⟩
    intro r member
    simp only [schedulePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [regsS, regsT, Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ GPR.rsp),
        Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ GPR.rsp), stack]
    · rw [regsS, regsT, Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ GPR.rbp),
        Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ GPR.rbp), output]
    · rw [regsS, regsT, Regs.get_set_same, Regs.get_set_same]
  exact congrArg₂ List.append reset (schedule_loop_public base start 11 (by decide) goS goT next zero a b apartS apartT)

set_option maxRecDepth 8192 in
theorem expand_public_trace (base : Val) {s t : Cpu} (same : PublicRegisters expandPublicRegisters s t)
    (pc : s.rip = expandPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (keyS keyT : AES128Key) (a : ExpandBodyAccess base s) (b : ExpandBodyAccess base t)
    (encodedS : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = keyS[i].toBitVec)
    (encodedT : ∀ i : Fin 16, t.mem.read (t.regs.get .rdi + BitVec.ofNat 64 i.val) = keyT[i].toBitVec) :
    expandEvents s = expandEvents t := by
  have pcT := same.pc.symm.trans pc
  have head := expand_prepare_public base same pc liveS liveT
  obtain ⟨_, outS, idxS, rconS, spS, _, locS, activeS⟩ := expand_prepare_effect base s liveS pc
  obtain ⟨_, outT, idxT, rconT, spT, _, locT, activeT⟩ := expand_prepare_effect base t liveT pcT
  have stack : expandStack s = expandStack t := by
    simp only [expandStack, Crypto.Poly1305.X86_64.callerStack, same.values .rsp (by simp [expandPublicRegisters])]
  have raw : PublicRegisters rawPublicRegisters (expandPrepare s) (expandPrepare t) := by
    refine ⟨locS.trans locT.symm, ?_⟩
    intro r member
    simp only [rawPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact spS.trans (stack.trans spT.symm)
    · exact idxS.trans idxT.symm
    · exact rconS.trans rconT.symm
  have wordsS := expand_prepared_words base s keyS liveS pc a.input encodedS
  have wordsT := expand_prepared_words base t keyT liveT pcT b.input encodedT
  have middle := raw_expansion_public_trace base keyS keyT 40 (by decide) raw locS activeS activeT idxS wordsS wordsT
    a.constants b.constants a.raw b.raw
  have resultS := raw_expansion_effect base (expandPrepare s) keyS 40 (by decide) locS activeS idxS wordsS a.constants a.raw
  have resultT := raw_expansion_effect base (expandPrepare t) keyT 40 (by decide) locT activeT idxT wordsT b.constants b.raw
  have packing := expand_packing_public base (s := expandedWords s) (t := expandedWords t) resultS.pc (resultS.pc.trans resultT.pc.symm)
    (resultS.stack.trans (spS.trans (stack.trans (spT.symm.trans resultT.stack.symm))))
    (resultS.schedule.trans (outS.trans ((same.values .rsi (by simp [expandPublicRegisters])).trans
      (outT.symm.trans resultT.schedule.symm)))) resultS.running resultT.running a.rounds b.rounds a.packing b.packing
  have postS := expand_body_effect base s keyS liveS pc a encodedS
  have postT := expand_body_effect base t keyT liveT pcT b encodedT
  have tail := caller_return_public 248#64 7 (postS.pc.trans postT.pc.symm) (postS.stack.trans (stack.trans postT.stack.symm))
    postS.live postT.live
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head middle) packing) tail

end Crypto.AES128CTR.X86_64
