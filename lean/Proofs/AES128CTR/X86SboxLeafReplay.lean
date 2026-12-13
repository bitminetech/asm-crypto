import Proofs.AES128CTR.X86SboxLeaf
import Proofs.AES128CTR.X86SboxCoreReplay
import Proofs.AES128CTR.X86BitsliceLeafReplay
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (DataPermitted execute_live_before)
open Crypto.HMACSHA256.X86_64 (releaseFrame release_step)

private def sboxAffine : List Instr := (List.finRange 8).flatMap affineLaneCode
private def releaseOffset : Nat := byteLength (sboxInstructions.take 524)

private def sboxBodyEvents (s : Cpu) : List Crypto.X86_64.Event :=
  (observations initializeCode s ++ sboxCoreEvents (initializeSbox s)) ++
    observations sboxAffine (executeSboxCore (initializeSbox s))

def sboxEvents (s : Cpu) : List Crypto.X86_64.Event :=
  let opened := sboxEnter s
  (((observations (leafEnterCode ++ [sboxReserve]) s ++ sboxBodyEvents opened) ++
    observations sboxReleaseCode (executeSboxBody opened)) ++ observations leafLeaveCode (sboxAtRestore s))

set_option maxRecDepth 8192 in
private theorem affine_span : 0x83c + (sboxAffine.map Instr.len).sum = releaseOffset := by decide +kernel

private theorem sbox_next_pc (base : Val) (off len : Nat) :
    sboxPC base off + BitVec.ofNat 64 len = sboxPC base (off + len) := by
  simp only [sboxPC, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem sbox_leaf_fragments_checked :
    checkFragment .sbox 0 (leafEnterCode ++ [sboxReserve]) = true ∧
    checkFragment .sbox 15 initializeCode = true ∧
    checkFragment .sbox 0x83c sboxAffine = true ∧
    checkFragment .sbox releaseOffset sboxReleaseCode = true ∧
    checkFragment .sbox (releaseOffset + 9) leafLeaveCode = true := by
  decide +kernel

structure SboxPermissions (a : Authority) (s : Cpu) : Prop where
  savedWrite : ∀ i : Fin 4, DataPermitted a ⟨true, leafStack s + BitVec.ofNat 64 (8 * i.val), 8⟩
  savedRead : ∀ i : Fin 5, DataPermitted a ⟨false, leafStack s + BitVec.ofNat 64 (8 * i.val), 8⟩
  scratchRead : ∀ off, off + 8 ≤ 320 → DataPermitted a ⟨false, sboxStack s + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 320 → DataPermitted a ⟨true, sboxStack s + BitVec.ofNat 64 off, 8⟩
  dataRead : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩
  dataWrite : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩

private theorem execute_flatmap {α : Type} (op : α → List Instr) (ops : List α) (s : Cpu) :
    execute (ops.flatMap op) s = ops.foldl (fun state x => execute (op x) state) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons]
    simp only [execute, List.foldl_append, List.foldl_cons] at ih ⊢
    exact ih _

private theorem initialize_code (s : Cpu) : execute initializeCode s = initializeSbox s :=
  execute_flatmap initializeLaneCode (List.finRange 8) s

private theorem affine_code (s : Cpu) :
    execute sboxAffine s = (List.finRange 8).foldl runAffineLane s :=
  execute_flatmap affineLaneCode (List.finRange 8) s

private theorem initialize_data (a : Authority) (s : Cpu)
    (read : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩)
    (write : ∀ off, off + 8 ≤ 128 → DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩) :
    DataGrants a initializeCode s := by
  apply DataGrants.of_fixed _ _ [.rsp, .rdi] (by decide +kernel)
  intro i found form hit
  have correct : initializeCode.all (fun j => ((ctrAccessForms j).getD []).all
      (fun f => wordWindow .rdi 64 false f || wordWindow .rsp 128 true f)) = true := by decide +kernel
  have rights := List.all_eq_true.mp (List.all_eq_true.mp correct i found) form hit
  simp only [Bool.or_eq_true] at rights
  exact rights.elim (fun h => word_window_grant a s .rdi 64 false form h read)
    (fun h => word_window_grant a s .rsp 128 true form h write)

private theorem linear_cursor (ops : List Instr) (s : Cpu)
    (checked : ops.all (fun i => operationChecked i && linear i) = true) (live : (execute ops s).ms = none) :
    (execute ops s).rip = s.rip + BitVec.ofNat 64 ((ops.map Instr.len).sum) := by
  induction ops generalizing s with
  | nil => simp [execute]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have before := execute_live_before (op :: tail) s live
    have after : (execute tail (step op s)).ms = none := live
    have running := execute_live_before tail (step op s) after
    have cursor := (operation_checked checked.1.1).next_pc before running checked.1.2
    change (execute tail (step op s)).rip = _
    rw [ih _ checked.2 after, cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl

attribute [local irreducible] executeSboxCore executeSboxBody initializeSbox

set_option maxRecDepth 8192 in
theorem sbox_body_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = sboxPC base 15)
    (apart : SboxInputSeparation s) (canonical : canonicalSpan (s.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29))
    (workspace : SboxWorkspacePermissions a s)
    (read : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩)
    (write : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (sboxBodyEvents s) (executeSboxBody s) ∧
      (executeSboxBody s).rip = sboxPC base releaseOffset ∧
      (sboxBodyEvents s).length ≤ 76 + 321 * sboxOperations.length := by
  let started := initializeSbox s
  let core := executeSboxCore started
  obtain ⟨values, saved, stack, ptr, active⟩ := initialize_effect s live apart
  have start : started.rip = sboxPC base 0x7d := by
    rw [show started.rip = _ from initialize_cursor s live, pc, sboxPC, BitVec.add_assoc]
    rfl
  have permitted : canonicalSpan started.rip ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [show started.rip = _ from initialize_cursor s live]
    exact canonical
  have initLive : (execute initializeCode s).ms = none := by rw [initialize_code]; exact active
  have enters := fragment_observed sbox_leaf_fragments_checked.2.1 (pc.trans (sbox_at base _))
    code entry (initialize_data a s read (fun n fit => workspace.write n (by omega))) initLive
  rw [initialize_code] at enters
  have rights : SboxWorkspacePermissions a started := by
    constructor <;> intro n inside <;> rw [stack]
    · exact workspace.read n inside
    · exact workspace.write n inside
  obtain ⟨ran, opsSize⟩ := sbox_core_native_observed base a started active start permitted rights (enters.keeps_code entry code) entry
  obtain ⟨_, regs, cursor⟩ := sbox_core_effect started active (saved.trans values.symm) permitted
  have next : core.rip = sboxPC base 0x83c := by
    rw [show core.rip = _ from cursor, start, sboxPC, BitVec.add_assoc]
    rfl
  have output (n : Nat) (inside : n + 8 ≤ 64) : DataPermitted a ⟨true, core.regs.get .rdi + BitVec.ofNat 64 n, 8⟩ := by
    rw [regs.output, ptr]
    exact write n inside
  have ready := enters.append ran
  have status : (execute sboxAffine core).ms = none := by
    rw [affine_code]
    exact (affine_fold_effect core regs.running _).2.2.2.2
  have finished := fragment_observed sbox_leaf_fragments_checked.2.2.1 (next.trans (sbox_at base _))
    (ready.keeps_code entry code) entry (data_grants_of_window a core _ .rdi 64 true (by decide +kernel) (by decide +kernel) output) status
  have position := linear_cursor sboxAffine core (by decide +kernel) status
  rw [next, sbox_next_pc, affine_span] at position
  have finalPC : (execute sboxAffine core).rip = sboxPC base releaseOffset := position
  rw [affine_code] at finalPC finished
  have body : CtrNativeRun base a core (observations sboxAffine core) (executeSboxBody s) := by
    simpa only [executeSboxBody, core, started] using finished
  have afterAffine : (executeSboxBody s).rip = sboxPC base releaseOffset := by
    simpa only [executeSboxBody, core, started] using finalPC
  refine ⟨ready.append body, afterAffine, ?_⟩
  simp only [sboxBodyEvents, List.length_append, observations_length,
    show initializeCode.length = 24 by decide +kernel, show sboxAffine.length = 52 by decide +kernel]
  change 24 + (sboxCoreEvents started).length + 52 ≤ _
  omega

attribute [local irreducible] sboxEnter sboxAtRestore

set_option maxRecDepth 8192 in
theorem sbox_leaf_native_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = sboxPC base 0)
    (apart : SboxLeafSeparation s) (canonical : canonicalSpan (s.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (perms : SboxPermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (sboxEvents s) (executeSbox s) ∧ (sboxEvents s).length ≤ 88 + 321 * sboxOperations.length := by
  let opened := sboxEnter s
  let mixed := executeSboxBody opened
  let ready := sboxAtRestore s
  have shape : execute (leafEnterCode ++ [sboxReserve]) s = sboxEnter s := by
    simp only [sboxEnter, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨_, sp, ptr, cursor, active⟩ := sbox_enter_effect s live
  have atBody : opened.rip = sboxPC base 15 := by rw [show opened.rip = _ from cursor, pc, sboxPC, BitVec.add_assoc]; rfl
  have canonicalCode : canonicalSpan (opened.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [show opened.rip = _ from cursor, BitVec.add_assoc]
    exact canonical
  have safe : SboxInputSeparation opened := by
    constructor
    intro i j
    rw [ptr, sp]
    exact Nat.le_trans (by decide) (apart.dataOutsideFrame i j)
  have data : DataGrants a (leafEnterCode ++ [sboxReserve]) s :=
    (data_grants_append _ _ _ _).mpr ⟨leaf_push_data a s live perms.savedWrite, ⟨⟨[], rfl, by simp⟩, True.intro⟩⟩
  have enteredLive : (execute (leafEnterCode ++ [sboxReserve]) s).ms = none := by rw [shape]; exact active
  have entered := fragment_observed sbox_leaf_fragments_checked.1 (pc.trans (sbox_at base _)) code entry data enteredLive
  rw [shape] at entered
  have workspace : SboxWorkspacePermissions a opened := by
    constructor <;> intro n fit <;> rw [sp]
    · exact perms.scratchRead n fit
    · exact perms.scratchWrite n fit
  obtain ⟨ran, bodyPC, bodySize⟩ := sbox_body_native base a opened active atBody safe canonicalCode workspace
    (fun n fit => by rw [ptr]; exact perms.dataRead n fit) (fun n fit => by rw [ptr]; exact perms.dataWrite n fit)
    (entered.keeps_code entry code) entry
  have through := entered.append ran
  obtain ⟨_, regs⟩ := sbox_body_effect opened active safe canonicalCode
  have release : ready = releaseFrame (sboxCleared mixed) 320#64 7 := by
    unfold ready sboxAtRestore
    exact sbox_release_effect _ regs.running
  have atPop : ready.rip = sboxPC base (releaseOffset + 9) := by
    rw [release, releaseFrame, sboxCleared, bodyPC, BitVec.add_assoc]
    exact sbox_next_pc base releaseOffset 9
  have stack : ready.regs.get .rsp = leafStack s := by
    simp only [release, releaseFrame, sboxCleared, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ GPR.rsp)]
    change (executeSboxBody opened).regs.get .rsp + 320#64 = leafStack s
    rw [regs.stack, show opened.regs.get .rsp = _ from sp, sboxStack, BitVec.sub_add_cancel]
  have released : ready.ms = none := (congrArg Cpu.ms release).trans regs.running
  have unwound := fragment_observed sbox_leaf_fragments_checked.2.2.2.1
    (bodyPC.trans (sbox_at base _)) (through.keeps_code entry code) entry
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, True.intro⟩⟩
    (by simpa only [ready, sboxAtRestore] using released)
  have back : CtrNativeRun base a mixed (observations sboxReleaseCode mixed) ready := by simpa only [ready, sboxAtRestore, mixed] using unwound
  have front := through.append back
  have final := (sbox_leaf_effect s live apart canonical target).2.2.2.2.2.2.2.1
  have done := fragment_observed sbox_leaf_fragments_checked.2.2.2.2 (atPop.trans (sbox_at base _))
    (front.keeps_code entry code) entry (leaf_pop_data a ready released (fun i => by rw [stack]; exact perms.savedRead i))
    (show (execute leafLeaveCode ready).ms = none from final)
  have finish : CtrNativeRun base a ready (observations leafLeaveCode ready) (executeSbox s) := by simpa only [executeSbox, ready] using done
  refine ⟨front.append finish, ?_⟩
  simp only [sboxEvents, List.length_append, observations_length, List.length_singleton,
    show (leafEnterCode ++ [sboxReserve]).length = 5 by decide +kernel, show leafLeaveCode.length = 5 by decide +kernel]
  change 5 + (sboxBodyEvents opened).length + 2 + 5 ≤ _
  omega

theorem sbox_leaf_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = sboxPC base 0)
    (apart : SboxLeafSeparation s) (canonical : canonicalSpan (s.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (perms : SboxPermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeSbox s) ∧ events.length ≤ 88 + 321 * sboxOperations.length :=
  ⟨_, sbox_leaf_native_observed base a s live pc apart canonical target perms code entry⟩

set_option maxRecDepth 8192 in
private theorem sbox_body_public {s t : Cpu} (same : PublicRegisters [.rsp, .rdi] s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (apartS : SboxInputSeparation s) (apartT : SboxInputSeparation t)
    (span : canonicalSpan (s.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29)) :
    sboxBodyEvents s = sboxBodyEvents t ∧ PublicRegisters [.rsp, .rdi] (executeSboxBody s) (executeSboxBody t) := by
  have spanT : canonicalSpan (t.rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29) := by rw [← same.pc]; exact span
  have initS := (initialize_effect s liveS apartS).2.2.2.2
  have initT := (initialize_effect t liveT apartT).2.2.2.2
  have first := public_fragment (ops := initializeCode) same (by decide +kernel)
    (by rw [initialize_code]; exact initS) (by rw [initialize_code]; exact initT)
  have ready := first.2
  rw [initialize_code, initialize_code] at ready
  have coreSpan : canonicalSpan (initializeSbox s).rip ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [initialize_cursor s liveS]; exact span
  have core := sbox_core_public_trace ready initS initT coreSpan
  obtain ⟨_, regsS, _⟩ := sbox_core_effect (initializeSbox s) initS
    ((initialize_effect s liveS apartS).2.1.trans (initialize_effect s liveS apartS).1.symm) coreSpan
  have coreSpanT : canonicalSpan (initializeSbox t).rip ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [initialize_cursor t liveT]; exact spanT
  obtain ⟨_, regsT, _⟩ := sbox_core_effect (initializeSbox t) initT
    ((initialize_effect t liveT apartT).2.1.trans (initialize_effect t liveT apartT).1.symm) coreSpanT
  have affine := public_fragment (ops := sboxAffine) core.2 (by decide +kernel)
    (by rw [affine_code]; exact (affine_fold_effect _ regsS.running _).2.2.2.2)
    (by rw [affine_code]; exact (affine_fold_effect _ regsT.running _).2.2.2.2)
  exact ⟨congrArg₂ List.append (congrArg₂ List.append first.1 core.1) affine.1, by
    simpa only [affine_code, executeSboxBody] using affine.2⟩

private theorem sbox_input_separated (s : Cpu) (apart : SboxLeafSeparation s) (live : s.ms = none) :
    SboxInputSeparation (sboxEnter s) := by
  obtain ⟨_, sp, ptr, _, _⟩ := sbox_enter_effect s live
  constructor
  intro i j
  rw [ptr, sp]
  exact Nat.le_trans (by decide) (apart.dataOutsideFrame i j)

set_option maxRecDepth 8192 in
theorem sbox_leaf_public_trace {s t : Cpu} (same : PublicRegisters [.rsp, .rdi] s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (apartS : SboxLeafSeparation s) (apartT : SboxLeafSeparation t)
    (span : canonicalSpan (s.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29)) :
    sboxEvents s = sboxEvents t := by
  have spanT : canonicalSpan (t.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by rw [← same.pc]; exact span
  have stack := same.values .rsp (by simp)
  have arg := same.values .rdi (by simp)
  have pushes := push_public leafSaveSlots same.pc stack liveS liveT
  have reserve : observations [sboxReserve] (execute leafEnterCode s) = observations [sboxReserve] (execute leafEnterCode t) := by
    change [( (execute leafEnterCode s).rip, sboxReserve, [])] = [((execute leafEnterCode t).rip, sboxReserve, [])]
    rw [congrArg Cpu.rip (bitslice_leaf_enter s liveS), congrArg Cpu.rip (bitslice_leaf_enter t liveT)]
    simp only [same.pc]
  obtain ⟨_, spS, ptrS, cursorS, activeS⟩ := sbox_enter_effect s liveS
  obtain ⟨_, spT, ptrT, cursorT, activeT⟩ := sbox_enter_effect t liveT
  have opened : PublicRegisters [.rsp, .rdi] (sboxEnter s) (sboxEnter t) := by
    refine ⟨by rw [cursorS, cursorT, same.pc], ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact spS.trans ((congrArg (fun p => p - 32#64 - 320#64) stack).trans spT.symm)
    · exact ptrS.trans (arg.trans ptrT.symm)
  have codeS : canonicalSpan ((sboxEnter s).rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [cursorS, BitVec.add_assoc]; exact span
  have codeT : canonicalSpan ((sboxEnter t).rip + 110#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [cursorT, BitVec.add_assoc]; exact spanT
  have separateS := sbox_input_separated s apartS liveS
  have separateT := sbox_input_separated t apartT liveT
  have body := sbox_body_public opened activeS activeT separateS separateT codeS
  have released : observations sboxReleaseCode (executeSboxBody (sboxEnter s)) =
      observations sboxReleaseCode (executeSboxBody (sboxEnter t)) := by
    have liveS := (sbox_body_effect (sboxEnter s) activeS separateS codeS).2.running
    have liveT := (sbox_body_effect (sboxEnter t) activeT separateT codeT).2.running
    change (_, sboxClear, []) :: (_, sboxRelease, []) :: [] = (_, sboxClear, []) :: (_, sboxRelease, []) :: []
    rw [sbox_clear_effect _ liveS, sbox_clear_effect _ liveT]
    simp only [sboxCleared, body.2.pc]
  have bodyS := (sbox_body_effect (sboxEnter s) activeS separateS codeS).2.running
  have bodyT := (sbox_body_effect (sboxEnter t) activeT separateT codeT).2.running
  have releaseAt (u : Cpu) (running : (executeSboxBody (sboxEnter u)).ms = none) :
      sboxAtRestore u = releaseFrame (sboxCleared (executeSboxBody (sboxEnter u))) 320#64 7 := by
    unfold sboxAtRestore
    exact sbox_release_effect _ running
  have pc : (sboxAtRestore s).rip = (sboxAtRestore t).rip := by
    rw [releaseAt s bodyS, releaseAt t bodyT]
    exact congrArg (fun pc => pc + 2#64 + 7#64) body.2.pc
  have leafSP : (sboxAtRestore s).regs.get .rsp = (sboxAtRestore t).regs.get .rsp := by
    rw [releaseAt s bodyS, releaseAt t bodyT]
    simp only [releaseFrame, sboxCleared, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : .rax ≠ GPR.rsp), body.2.values .rsp (by simp)]
  have finish := pop_public leafSaveSlots.reverse (by decide +kernel) pc leafSP
    ((congrArg Cpu.ms (releaseAt s bodyS)).trans bodyS) ((congrArg Cpu.ms (releaseAt t bodyT)).trans bodyT)
  have start : observations (leafEnterCode ++ [sboxReserve]) s = observations (leafEnterCode ++ [sboxReserve]) t := by
    rw [observations_append, observations_append]
    exact congrArg₂ List.append pushes reserve
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append start body.1) released) finish

end Crypto.AES128CTR.X86_64
