import Proofs.AES128CTR.X86MixLeaf
import Proofs.AES128CTR.X86MixColumnReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.HMACSHA256.X86_64 (release_step releaseFrame)
open Crypto.ARM64.Imported (region_store_delta)
open Crypto.X86_64 (Event)

structure MixPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  literals : MixLiteralPermissions base a
  input : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩
  output : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩
  scratchRead : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, mixStack s + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨true, mixStack s + BitVec.ofNat 64 off, 8⟩
  key : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rsi) i, 8⟩
  link : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩

set_option maxRecDepth 8192 in
theorem mix_leaf_fragments_checked :
    checkFragment .mix 3 mixEnterCode = true ∧ checkFragment .mix 0x154 mixLeaveCode = true := by
  decide +kernel

private theorem reset_data (a : Authority) (s : Cpu) : DataGrants a [mixResetIndex] s := ⟨⟨[], rfl, by simp⟩, True.intro⟩

private theorem reset_code (s : Cpu) : execute [mixResetIndex] s = step mixResetIndex s := rfl

def copyColumnsEvents (s : Cpu) : List Event :=
  (observations columnCode s ++ observations [mixResetIndex] (finishMixColumns s)) ++
    transferLoopEvents (step mixResetIndex (finishMixColumns s)) false 8

def mixColumnsEvents (s : Cpu) : List Event :=
  (mixRowsEvents s 8 ++ observations (mixColumnGate 0x66#64) (mixRowsEnd s)) ++
    if mixColumnsEnabled s then copyColumnsEvents (mixColumnsGuard s) else []

def mixRoundEvents (s : Cpu) : List Event :=
  (mixColumnsEvents s ++ observations [mixResetIndex] (mixColumnsEnd s)) ++
    transferLoopEvents (mixBeforeKey s) true 8

def mixLeafEvents (s : Cpu) : List Event :=
  (observations mixEnterCode s ++ mixRoundEvents (mixEntry s)) ++
    observations mixLeaveCode (mixRoundBody s)

set_option maxRecDepth 8192 in
private theorem copy_columns_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = mixPC base 0xdd)
    (apart : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp)) (targets : MixTargets base)
    (columns : MixColumnPermissions a s) (output : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (copyColumnsEvents s) (copyMixedColumns s) ∧
      (copyMixedColumns s).rip = mixPC base 0x143 ∧ (copyMixedColumns s).ms = none ∧ (copyColumnsEvents s).length = 60 := by
  let finished := finishMixColumns s
  let ready := step mixResetIndex finished
  have front := finish_columns_observed base a s live pc apart columns code entry
  obtain ⟨_, _, kept, active, cursor, _⟩ := finish_mix_columns_effect s live apart
  have atReset : finished.rip = mixPC base 0x132 := by rw [show finished.rip = _ from cursor, pc, mix_pc_add]
  obtain ⟨regs, _, running, resetPC⟩ := mix_reset_effect finished active
  have reset := fragment_observed mix_column_fragments_checked.2.2.1 (atReset.trans (mix_at base _))
    (front.keeps_code entry code) entry (reset_data a finished) running
  rw [reset_code] at reset
  have through := front.append reset
  have ptr (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rax) (c : r ≠ .r9) : ready.regs.get r = s.regs.get r := by
    rw [show ready.regs = _ from regs, Regs.get_set_ne _ _ _ _ a.symm]
    exact kept r b c
  have index : ready.regs.get .rcx = 0#64 := by rw [show ready.regs = _ from regs, Regs.get_set_same]
  have atCopy : ready.rip = mixPC base (transferPC false) := by rw [show ready.rip = _ from resetPC, atReset, mix_pc_add]; rfl
  have source : ready.regs.get (transferSourceRegister false) = s.regs.get .rsp := ptr .rsp (by decide) (by decide) (by decide)
  have dst := ptr .rdi (by decide) (by decide) (by decide)
  have separated : TransferSeparation ready false := by
    unfold TransferSeparation
    rw [source, dst]
    exact apart.scratchOutside
  have rights : TransferPermissions a ready false := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [source]
      exact columns.scratchRead (8 * i.val) (by have := i.isLt; omega)
    · intro impossible; cases impossible
    · intro i
      rw [dst]
      exact output i
  obtain ⟨back, tailSize⟩ := transfer_loop_observed base a ready false 8 (by decide) running atCopy index
    targets.copyLoop separated rights (through.keeps_code entry code) entry
  have copied := transfer_progress base ready false 8 (by decide) running index atCopy targets.copyLoop separated
  refine ⟨through.append back, copied.pc, copied.live, ?_⟩
  simp only [copyColumnsEvents, List.length_append, observations_length, List.length_singleton,
    show columnCode.length = 19 by decide +kernel, show (transferLoopEvents (step mixResetIndex (finishMixColumns s)) false 8).length = 40 from tailSize]

structure MixRoundPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  masks : MixLiteralPermissions base a
  rows : MixRowPermissions a s
  columns : MixColumnPermissions a s

attribute [local irreducible] mixRowsEnd mixColumnsGuard mixColumnsEnd runMixRows

set_option maxRecDepth 8192 in
private theorem columns_taken_native (base : Val) (a : Authority) (s tested : Cpu)
    (active : tested.ms = none) (pc : tested.rip = mixPC base (if mixColumnsEnabled s then 0xdd else 0x143))
    (preserved : ∀ r, keepRowRegister r → r ≠ .rcx → tested.regs.get r = s.regs.get r)
    (targets : MixTargets base) (geometry : MixRowsMemory base s) (perms : MixRoundPermissions base a s)
    (code : CtrCodeLoaded base tested) (entry : CtrCodeAuthority base a) :
    let out := if mixColumnsEnabled s then copyMixedColumns tested else tested
    let events := if mixColumnsEnabled s then copyColumnsEvents tested else []
    CtrNativeRun base a tested events out ∧ out.rip = mixPC base 0x143 ∧ out.ms = none ∧ events.length ≤ 60 := by
  dsimp only
  by_cases columns : mixColumnsEnabled s = true
  · simp only [if_pos columns]
    have location : tested.rip = mixPC base 0xdd := by simpa only [if_pos columns] using pc
    have data := preserved .rdi (by decide) (by decide)
    have temp := preserved .rsp (by decide) (by decide)
    have apart : MixPlaneSeparation (tested.regs.get .rdi) (tested.regs.get .rsp) := by
      rw [data, temp]; exact geometry.separate columns
    have rights : MixColumnPermissions a tested := by
      constructor <;> intro n inside
      · rw [data]; exact perms.columns.input n inside
      · rw [temp]; exact perms.columns.scratchRead n inside
      · rw [temp]; exact perms.columns.scratchWrite n inside
    obtain ⟨mixed, now, running, tailSize⟩ := copy_columns_native base a tested active location apart targets rights
      (fun i => by rw [data]; exact perms.rows.output i) code entry
    exact ⟨mixed, now, running, tailSize.le⟩
  · simp only [if_neg columns]
    exact ⟨.nil tested, by simpa only [if_neg columns] using pc, active, by decide⟩

set_option maxRecDepth 8192 in
private theorem columns_gate_native (base : Val) (a : Authority) (s tested : Cpu) (live : tested.ms = none)
    (pc : tested.rip = mixPC base 0xd8) (mode : tested.regs.get .rdx = s.regs.get .rdx) (targets : MixTargets base)
    (code : CtrCodeLoaded base tested) (entry : CtrCodeAuthority base a) :
    let out := execute (mixColumnGate 0x66#64) tested
    CtrNativeRun base a tested (observations (mixColumnGate 0x66#64) tested) out ∧ out.ms = none ∧ out.regs = tested.regs ∧
      out.rip = mixPC base (if mixColumnsEnabled s then 0xdd else 0x143) := by
  have canJump : canonical (tested.rip + (5#64 + 0x66#64)) = true := by
    rw [pc, show 5#64 + 0x66#64 = BitVec.ofNat 64 107 from rfl, mix_pc_add]
    exact targets.afterColumns
  obtain ⟨cursor, regs, _, active⟩ := mix_column_gate_effect tested 0x66#64 live canJump
  have safe : DataGrants a (mixColumnGate 0x66#64) tested := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have ran := fragment_observed mix_column_fragments_checked.1 (pc.trans (mix_at base _)) code entry safe active
  refine ⟨ran, active, regs, ?_⟩
  rw [cursor, mode, pc]
  by_cases last : s.regs.get .rdx = 0#64
  · have disabled : ¬ mixColumnsEnabled s = true := by simp [mixColumnsEnabled, last]
    rw [if_pos last, if_neg disabled]
    exact mix_pc_add base 0xd8 107
  · have enabled : mixColumnsEnabled s = true := by simp [mixColumnsEnabled, last]
    rw [if_neg last, if_pos enabled]
    exact mix_pc_add base 0xd8 5

set_option maxRecDepth 8192 in
private theorem mix_columns_path (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = mixPC base 9) (index : s.regs.get .rcx = 0#64)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (targets : MixTargets base) (geometry : MixRowsMemory base s) (perms : MixRoundPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixColumnsEvents s) (mixColumnsEnd s) ∧ (mixColumnsEnd s).rip = mixPC base 0x143 ∧
      (mixColumnsEnd s).ms = none ∧ (mixColumnsEvents s).length ≤ 462 := by
  obtain ⟨front, headSize⟩ := mix_rows_observed base a s 8 (by decide) live pc index rows rotations
    targets.rowStore targets.rowLoop geometry perms.rows perms.masks code entry
  have effect := mix_rows_effect base s 8 (by decide) live pc index rows rotations targets.rowStore targets.rowLoop geometry
  have shape : mixColumnsEnd s = (if mixColumnsEnabled s then copyMixedColumns (execute (mixColumnGate 0x66#64) (runMixRows s 8))
      else execute (mixColumnGate 0x66#64) (runMixRows s 8)) := by
    simp only [mixColumnsEnd, mixColumnsGuard, mixRowsEnd]
  rw [shape]
  unfold mixColumnsEvents mixColumnsGuard mixRowsEnd
  generalize runMixRows s 8 = afterRows at front effect ⊢
  have rowPC : afterRows.rip = mixPC base 0xd8 := effect.pc
  obtain ⟨guarded, running, regs, cursor⟩ := columns_gate_native base a s afterRows effect.live rowPC
    (effect.regs .rdx (by decide) (by decide)) targets (front.keeps_code entry code) entry
  generalize execute (mixColumnGate 0x66#64) afterRows = tested at guarded running regs cursor ⊢
  have gate := front.append guarded
  have preserved (r : GPR) (safe : keepRowRegister r) (other : r ≠ .rcx) : tested.regs.get r = s.regs.get r :=
    (congrArg (fun rs : Regs => rs.get r) regs).trans (effect.regs r safe other)
  obtain ⟨back, after, active, tailSize⟩ := columns_taken_native base a s tested running cursor preserved targets geometry perms
    (gate.keeps_code entry code) entry
  exact ⟨gate.append back, after, active, by
    simp only [List.length_append, observations_length, show (mixColumnGate 0x66#64).length = 2 from rfl]
    omega⟩

set_option maxRecDepth 8192 in
private theorem mix_body_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = mixPC base 9)
    (index : s.regs.get .rcx = 0#64) (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (targets : MixTargets base) (geometry : MixRowsMemory base s) (perms : MixRoundPermissions base a s)
    (key : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rsi) i, 8⟩)
    (keyOutside : ∀ i j : Fin 8, 64 ≤ (laneAddress (s.regs.get .rsi) i + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixRoundEvents s) (runTransfers (mixBeforeKey s) true 8) ∧
      (runTransfers (mixBeforeKey s) true 8).rip = mixPC base 0x154 ∧
      (runTransfers (mixBeforeKey s) true 8).regs.get .rsp = s.regs.get .rsp ∧
      (runTransfers (mixBeforeKey s) true 8).ms = none ∧ (mixRoundEvents s).length ≤ 503 := by
  let columns := mixColumnsEnd s
  let ready := mixBeforeKey s
  obtain ⟨front, cursor, active, headSize⟩ := mix_columns_path base a s live pc index rows rotations targets geometry perms code entry
  obtain ⟨_, frame, zero, atKey⟩ := mix_before_key_effect base s live pc index rows rotations targets geometry
  have reset := fragment_observed mix_column_fragments_checked.2.2.2 (cursor.trans (mix_at base _))
    (front.keeps_code entry code) entry (reset_data a columns) (show (execute [mixResetIndex] columns).ms = none from frame.live)
  rw [reset_code] at reset
  have guard : CtrNativeRun base a columns (observations [mixResetIndex] columns) ready := reset
  have through := front.append guard
  have source : ready.regs.get (transferSourceRegister true) = s.regs.get .rsi := frame.regs _ (by decide) (by decide)
  have target := frame.regs .rdi (by decide) (by decide)
  have apart : TransferSeparation ready true := by
    unfold TransferSeparation
    rw [source, target]
    intro i j k
    exact region_store_delta _ _ _ _ _ (by have := j.isLt; omega) (keyOutside i k)
  have rights : TransferPermissions a ready true := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; rw [source]; exact key i
    · intro _ i; rw [target]; exact perms.columns.input (8 * i.val) (by have := i.isLt; omega)
    · intro i; rw [target]; exact perms.rows.output i
  obtain ⟨ran, tailSize⟩ := transfer_loop_observed base a ready true 8 (by decide) frame.live atKey zero
    targets.keyLoop apart rights (through.keeps_code entry code) entry
  have effect := transfer_progress base ready true 8 (by decide) frame.live zero atKey targets.keyLoop apart
  change (transferLoopEvents (mixBeforeKey s) true 8).length = 40 at tailSize
  exact ⟨through.append ran, effect.pc,
    (effect.regs _ (by decide) (by decide)).trans (frame.regs _ (by decide) (by decide)), effect.live,
    by simp only [mixRoundEvents, List.length_append, observations_length, List.length_singleton, tailSize]; omega⟩

attribute [local irreducible] mixRoundBody

set_option maxRecDepth 8192 in
theorem mix_leaf_observed (base : Val) (a : Authority) (s : Cpu) (pc : s.rip = mixPC base 3) (live : s.ms = none)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : MixLeafAccess base s) (perms : MixPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (mixLeafEvents s) (executeMix s) ∧ (mixLeafEvents s).length ≤ 508 := by
  let ready := mixEntry s
  let finished := mixRoundBody s
  obtain ⟨regs, mem, active, cursor⟩ := mix_enter_effect s live
  have data : DataGrants a mixEnterCode s := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have front := fragment_observed mix_leaf_fragments_checked.1 (pc.trans (mix_at base _)) code entry data active
  have next : ready.rip = mixPC base 9 := by rw [show ready.rip = _ from cursor, pc, mix_pc_add]
  have index : ready.regs.get .rcx = 0#64 := by rw [show ready.regs = _ from regs, Regs.get_set_same]
  have stack : ready.regs.get .rsp = mixStack s := by
    rw [show ready.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp), Regs.get_set_same]
  have preserve (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rsp) : ready.regs.get r = s.regs.get r := by
    rw [show ready.regs = _ from regs, Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm]
  have input := preserve .rdi (by decide) (by decide)
  have key := preserve .rsi (by decide) (by decide)
  have columns : MixColumnPermissions a ready := by
    constructor <;> intro n h
    · rw [input]; exact perms.input n h
    · rw [stack]; exact perms.scratchRead n h
    · rw [stack]; exact perms.scratchWrite n h
  have writes (i : Fin 8) : DataPermitted a ⟨true, laneAddress (ready.regs.get .rdi) i, 8⟩ := by rw [input]; exact perms.output i
  have rows : MixRowPermissions a ready := by
    refine ⟨fun i => columns.input (8 * i.val) (by have := i.isLt; omega),
      fun _ i => columns.scratchWrite (8 * i.val) (by have := i.isLt; omega), writes⟩
  have rowMasks : ShiftRowsLiterals base ready.mem := by rw [show ready.mem = _ from mem]; exact access.rows
  have rotations : RotationLiterals base ready.mem := by rw [show ready.mem = _ from mem]; exact access.rotations
  have outside (i j : Fin 8) : 64 ≤ (laneAddress (ready.regs.get .rsi) i + BitVec.ofNat 64 j.val - ready.regs.get .rdi).toNat := by
    rw [key]; exact (access.keyOutside i j).data
  obtain ⟨ran, atReturn, bodyStack, running, midSize⟩ := mix_body_native base a ready active next index
    rowMasks rotations access.targets access.workspace ⟨perms.literals, rows, columns⟩ (fun i => by rw [key]; exact perms.key i)
    outside (front.keeps_code entry code) entry
  have body : CtrNativeRun base a ready (mixRoundEvents ready) finished := by simpa only [finished, mixRoundBody, ready] using ran
  have through := front.append body
  have leaving : finished.ms = none := by simpa only [finished, mixRoundBody, ready] using running
  have priorStack : finished.regs.get .rsp = mixStack s := by
    simpa only [finished, mixRoundBody, ready] using bodyStack.trans stack
  let zeroed := step mixStatus finished
  obtain ⟨zeroRegs, zeroMem, zeroLive, _⟩ := mix_status_effect finished leaving
  have zeroStack : zeroed.regs.get .rsp = finished.regs.get .rsp := by
    change (step mixStatus finished).regs.get .rsp = _
    rw [zeroRegs]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have release := release_step zeroed 72#64 4 zeroLive
  have rest : DataGrants a mixLeaveCode finished := by
    refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[⟨false, s.regs.get .rsp, 8⟩], ?_, ?_⟩, True.intro⟩
    · change ctrAccesses (step mixRelease zeroed) ⟨.ret, 1⟩ = _
      rw [show step mixRelease zeroed = _ from release]
      simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, releaseFrame,
        Regs.get_set_same, zeroStack, priorStack, mixStack, BitVec.sub_add_cancel]
    · intro event hit
      obtain rfl := List.mem_singleton.mp hit
      exact perms.link
  have state := (mix_leaf_effect base s access pc live returnTarget).2.2.2.2.1
  have returned := fragment_observed mix_leaf_fragments_checked.2
    ((show finished.rip = mixPC base 0x154 by simpa only [finished, mixRoundBody, ready] using atReturn).trans (mix_at base _))
    (through.keeps_code entry code) entry rest (show (execute mixLeaveCode finished).ms = none from state)
  change (mixRoundEvents (mixEntry s)).length ≤ 503 at midSize
  exact ⟨through.append returned, by
    simp only [mixLeafEvents, List.length_append, observations_length, show mixEnterCode.length = 2 from rfl,
      show mixLeaveCode.length = 3 from rfl]
    omega⟩

theorem mix_leaf_native (base : Val) (a : Authority) (s : Cpu) (pc : s.rip = mixPC base 3) (live : s.ms = none)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : MixLeafAccess base s) (perms : MixPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeMix s) ∧ events.length ≤ 508 :=
  ⟨_, mix_leaf_observed base a s pc live returnTarget access perms code entry⟩

attribute [local semireducible] mixRowsEnd mixColumnsGuard

private theorem reset_public {s t : Cpu} (pc : s.rip = t.rip) :
    observations [mixResetIndex] s = observations [mixResetIndex] t := by
  change [(s.rip, mixResetIndex, [])] = [(t.rip, mixResetIndex, [])]
  rw [pc]

set_option maxRecDepth 8192 in
private theorem copy_columns_public (base : Val) {s t : Cpu} (same : PublicRegisters [.rdi, .rsp] s t)
    (pc : s.rip = mixPC base 0xdd) (liveS : s.ms = none) (liveT : t.ms = none)
    (apartS : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp))
    (apartT : MixPlaneSeparation (t.regs.get .rdi) (t.regs.get .rsp))
    (loop : canonical (mixPC base (transferPC false)) = true) : copyColumnsEvents s = copyColumnsEvents t := by
  have front := finish_columns_public same liveS liveT apartS apartT
  obtain ⟨_, _, keepS, runS, pcS, _⟩ := finish_mix_columns_effect s liveS apartS
  obtain ⟨_, _, keepT, runT, pcT, _⟩ := finish_mix_columns_effect t liveT apartT
  have reset := reset_public (pcS.trans (by rw [pcT, same.pc]))
  obtain ⟨regsS, _, liveS', cursorS⟩ := mix_reset_effect (finishMixColumns s) runS
  obtain ⟨regsT, _, liveT', cursorT⟩ := mix_reset_effect (finishMixColumns t) runT
  let left := step mixResetIndex (finishMixColumns s)
  let right := step mixResetIndex (finishMixColumns t)
  have loc : left.rip = mixPC base (transferPC false) := by
    rw [show left.rip = _ from cursorS, pcS, pc, BitVec.add_assoc, show 85#64 + 2#64 = BitVec.ofNat 64 87 from rfl, mix_pc_add]
    rfl
  have zeroS : left.regs.get .rcx = 0#64 := by rw [show left.regs = _ from regsS, Regs.get_set_same]
  have zeroT : right.regs.get .rcx = 0#64 := by rw [show right.regs = _ from regsT, Regs.get_set_same]
  have leftArg (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rax) (c : r ≠ .r9) : left.regs.get r = s.regs.get r := by
    rw [show left.regs = _ from regsS, Regs.get_set_ne _ _ _ _ a.symm, keepS r b c]
  have rightArg (r : GPR) (a : r ≠ .rcx) (b : r ≠ .rax) (c : r ≠ .r9) : right.regs.get r = t.regs.get r := by
    rw [show right.regs = _ from regsT, Regs.get_set_ne _ _ _ _ a.symm, keepT r b c]
  have leftTransfer : TransferSeparation left false := by
    unfold TransferSeparation
    simp only [transferSourceRegister, Bool.false_eq_true, if_false,
      leftArg .rdi (by decide) (by decide) (by decide), leftArg .rsp (by decide) (by decide) (by decide)]
    exact apartS.scratchOutside
  have rightTransfer : TransferSeparation right false := by
    unfold TransferSeparation
    simp only [transferSourceRegister, Bool.false_eq_true, if_false,
      rightArg .rdi (by decide) (by decide) (by decide), rightArg .rsp (by decide) (by decide) (by decide)]
    exact apartT.scratchOutside
  have state : PublicRegisters (transferPublicRegisters false) left right := by
    refine ⟨by rw [show left.rip = _ from cursorS, show right.rip = _ from cursorT, pcS, pcT, same.pc], ?_⟩
    intro r member
    simp only [transferPublicRegisters, transferSourceRegister, Bool.false_eq_true, if_false,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [leftArg .rdi (by decide) (by decide) (by decide), rightArg .rdi (by decide) (by decide) (by decide)]
      exact same.values .rdi (by simp)
    · exact zeroS.trans zeroT.symm
    · rw [leftArg .rsp (by decide) (by decide) (by decide), rightArg .rsp (by decide) (by decide) (by decide)]
      exact same.values .rsp (by simp)
  exact congrArg₂ List.append (congrArg₂ List.append front reset)
    (transfer_loop_public base false 8 (by decide) state liveS' liveT' loc zeroS loop leftTransfer rightTransfer)

set_option maxRecDepth 8192 in
private theorem columns_path_public (base : Val) {s t : Cpu}
    (same : PublicRegisters [.rdi, .rsp, .rcx, .rdx] s t)
    (pc : s.rip = mixPC base 9) (zero : s.regs.get .rcx = 0#64) (liveS : s.ms = none) (liveT : t.ms = none)
    (rowsS : ShiftRowsLiterals base s.mem) (rowsT : ShiftRowsLiterals base t.mem)
    (rotS : RotationLiterals base s.mem) (rotT : RotationLiterals base t.mem)
    (targets : MixTargets base) (geometryS : MixRowsMemory base s) (geometryT : MixRowsMemory base t) :
    mixColumnsEvents s = mixColumnsEvents t := by
  have pcT := same.pc.symm.trans pc
  have zeroT := (same.values .rcx (by simp)).symm.trans zero
  have rows := mix_rows_public base same 8 (by decide) pc zero liveS liveT rowsS rowsT rotS rotT
    targets.rowStore targets.rowLoop geometryS geometryT
  have left := mix_rows_effect base s 8 (by decide) liveS pc zero rowsS rotS targets.rowStore targets.rowLoop geometryS
  have right := mix_rows_effect base t 8 (by decide) liveT pcT zeroT rowsT rotT targets.rowStore targets.rowLoop geometryT
  have leftPC : (mixRowsEnd s).rip = mixPC base 0xd8 := by
    simpa only [mixRowsEnd, if_neg (Nat.lt_irrefl 8)] using left.pc
  have rightPC : (mixRowsEnd t).rip = mixPC base 0xd8 := by
    simpa only [mixRowsEnd, if_neg (Nat.lt_irrefl 8)] using right.pc
  have gate := mix_gate_public 0x66#64 (leftPC.trans rightPC.symm) left.live right.live
  have modeReg := same.values .rdx (by simp)
  have mode : mixColumnsEnabled s = mixColumnsEnabled t := by unfold mixColumnsEnabled; rw [modeReg]
  unfold mixColumnsEvents
  rw [rows, gate, mode]
  by_cases enabled : mixColumnsEnabled t = true
  · simp only [if_pos enabled]
    have leftTarget : canonical ((mixRowsEnd s).rip + (5#64 + 0x66#64)) = true := by
      rw [leftPC, show 5#64 + 0x66#64 = BitVec.ofNat 64 107 from rfl, mix_pc_add]; exact targets.afterColumns
    have rightTarget : canonical ((mixRowsEnd t).rip + (5#64 + 0x66#64)) = true := by rw [rightPC, ← leftPC]; exact leftTarget
    obtain ⟨cursorS, regsS, _, guardS⟩ := mix_column_gate_effect (mixRowsEnd s) 0x66#64 left.live leftTarget
    obtain ⟨cursorT, regsT, _, guardT⟩ := mix_column_gate_effect (mixRowsEnd t) 0x66#64 right.live rightTarget
    have takenT : t.regs.get .rdx ≠ 0#64 := by
      intro last
      simp [mixColumnsEnabled, last] at enabled
    have takenS : s.regs.get .rdx ≠ 0#64 := by rwa [modeReg]
    have guardPCs : (mixColumnsGuard s).rip = mixPC base 0xdd := by
      change (execute (mixColumnGate 0x66#64) (mixRowsEnd s)).rip = _
      rw [cursorS, show (mixRowsEnd s).regs.get .rdx = _ from left.regs .rdx (by decide) (by decide), if_neg takenS, leftPC, mix_pc_add]
    have guardPCt : (mixColumnsGuard t).rip = mixPC base 0xdd := by
      change (execute (mixColumnGate 0x66#64) (mixRowsEnd t)).rip = _
      rw [cursorT, show (mixRowsEnd t).regs.get .rdx = _ from right.regs .rdx (by decide) (by decide), if_neg takenT, rightPC, mix_pc_add]
    have keepS (r : GPR) (kept : keepRowRegister r) (other : r ≠ .rcx) : (mixColumnsGuard s).regs.get r = s.regs.get r :=
      (congrArg (·.get r) regsS).trans (left.regs r kept other)
    have keepT (r : GPR) (kept : keepRowRegister r) (other : r ≠ .rcx) : (mixColumnsGuard t).regs.get r = t.regs.get r :=
      (congrArg (·.get r) regsT).trans (right.regs r kept other)
    have pair : PublicRegisters [.rdi, .rsp] (mixColumnsGuard s) (mixColumnsGuard t) := by
      refine ⟨guardPCs.trans guardPCt.symm, ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [keepS .rdi (by decide) (by decide), keepT .rdi (by decide) (by decide)]
        exact same.values .rdi (by simp)
      · rw [keepS .rsp (by decide) (by decide), keepT .rsp (by decide) (by decide)]
        exact same.values .rsp (by simp)
    rw [copy_columns_public base pair guardPCs guardS guardT
      (by rw [keepS .rdi (by decide) (by decide), keepS .rsp (by decide) (by decide)]; exact geometryS.separate (mode.trans enabled))
      (by rw [keepT .rdi (by decide) (by decide), keepT .rsp (by decide) (by decide)]; exact geometryT.separate enabled)
      targets.copyLoop]
  · simp only [if_neg enabled]

private theorem reset_input_pc (s : Cpu) (live : (step mixResetIndex s).ms = none)
    {pc : Val} (next : (step mixResetIndex s).rip = pc + 2#64) : s.rip = pc := by
  have before : s.ms = none := Crypto.Poly1305.X86_64.execute_live_before [mixResetIndex] _ live
  have moved := (mix_reset_effect s before).2.2.2
  rw [next] at moved
  exact (BitVec.add_left_inj 2#64).mp moved.symm

set_option maxRecDepth 8192 in
private theorem mix_body_public (base : Val) {s t : Cpu}
    (same : PublicRegisters [.rdi, .rsp, .rcx, .rdx, .rsi] s t)
    (pc : s.rip = mixPC base 9) (zero : s.regs.get .rcx = 0#64) (liveS : s.ms = none) (liveT : t.ms = none)
    (rowsS : ShiftRowsLiterals base s.mem) (rowsT : ShiftRowsLiterals base t.mem)
    (rotS : RotationLiterals base s.mem) (rotT : RotationLiterals base t.mem)
    (targets : MixTargets base) (geometryS : MixRowsMemory base s) (geometryT : MixRowsMemory base t)
    (keyS : ∀ i j : Fin 8, 64 ≤ (laneAddress (s.regs.get .rsi) i + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat)
    (keyT : ∀ i j : Fin 8, 64 ≤ (laneAddress (t.regs.get .rsi) i + BitVec.ofNat 64 j.val - t.regs.get .rdi).toNat) :
    mixRoundEvents s = mixRoundEvents t ∧
      PublicRegisters [.rsp] (runTransfers (mixBeforeKey s) true 8) (runTransfers (mixBeforeKey t) true 8) ∧
      (runTransfers (mixBeforeKey s) true 8).ms = none ∧ (runTransfers (mixBeforeKey t) true 8).ms = none := by
  have rowArgs : [.rdi, .rsp, .rcx, .rdx] ⊆ ([.rdi, .rsp, .rcx, .rdx, .rsi] : List GPR) := by
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp
  have columns := columns_path_public base (same.restrict rowArgs) pc zero liveS liveT
    rowsS rowsT rotS rotT targets geometryS geometryT
  have entryT := same.pc.symm.trans pc
  have countT := (same.values .rcx (by simp)).symm.trans zero
  obtain ⟨_, prepS, indexS, keyPCs⟩ := mix_before_key_effect base s liveS pc zero rowsS rotS targets geometryS
  obtain ⟨_, prepT, indexT, keyPCt⟩ := mix_before_key_effect base t liveT entryT countT rowsT rotT targets geometryT
  have startS : (mixColumnsEnd s).rip = mixPC base 0x143 := reset_input_pc (mixColumnsEnd s) prepS.live (by rw [show (step mixResetIndex (mixColumnsEnd s)).rip = _ from keyPCs, mix_pc_add]; rfl)
  have startT : (mixColumnsEnd t).rip = mixPC base 0x143 := reset_input_pc (mixColumnsEnd t) prepT.live (by rw [show (step mixResetIndex (mixColumnsEnd t)).rip = _ from keyPCt, mix_pc_add]; rfl)
  have reset := reset_public (startS.trans startT.symm)
  have state : PublicRegisters (transferPublicRegisters true) (mixBeforeKey s) (mixBeforeKey t) := by
    refine ⟨keyPCs.trans keyPCt.symm, ?_⟩
    intro r member
    simp only [transferPublicRegisters, transferSourceRegister, if_true, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [prepS.regs .rdi (by decide) (by decide), prepT.regs .rdi (by decide) (by decide)]
      exact same.values .rdi (by simp)
    · exact indexS.trans indexT.symm
    · rw [prepS.regs .rsi (by decide) (by decide), prepT.regs .rsi (by decide) (by decide)]
      exact same.values .rsi (by simp)
  have separate (u : Cpu) (frame : MixStageFrame u (mixBeforeKey u))
      (key : ∀ i j : Fin 8, 64 ≤ (laneAddress (u.regs.get .rsi) i + BitVec.ofNat 64 j.val - u.regs.get .rdi).toNat) :
      TransferSeparation (mixBeforeKey u) true := by
    unfold TransferSeparation
    simp only [transferSourceRegister, if_true, frame.regs .rsi (by decide) (by decide), frame.regs .rdi (by decide) (by decide)]
    intro i j k
    exact region_store_delta _ _ _ _ _ (by have := j.isLt; omega) (key i k)
  have apartS := separate s prepS keyS
  have apartT := separate t prepT keyT
  have keys := transfer_loop_public base true 8 (by decide) state prepS.live prepT.live keyPCs indexS targets.keyLoop apartS apartT
  have outS := transfer_progress base (mixBeforeKey s) true 8 (by decide) prepS.live indexS keyPCs targets.keyLoop apartS
  have outT := transfer_progress base (mixBeforeKey t) true 8 (by decide) prepT.live indexT keyPCt targets.keyLoop apartT
  refine ⟨congrArg₂ List.append (congrArg₂ List.append columns reset) keys, ⟨outS.pc.trans outT.pc.symm, ?_⟩, outS.live, outT.live⟩
  intro r member
  rw [List.mem_singleton.mp member, outS.regs .rsp (by decide) (by decide), outT.regs .rsp (by decide) (by decide),
    prepS.regs .rsp (by decide) (by decide), prepT.regs .rsp (by decide) (by decide)]
  exact same.values .rsp (by simp)

set_option maxRecDepth 8192 in
theorem mix_leaf_public_trace (base : Val) {s t : Cpu} (same : PublicRegisters [.rdi, .rsp, .rdx, .rsi] s t)
    (pc : s.rip = mixPC base 3) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : MixLeafAccess base s) (b : MixLeafAccess base t) : mixLeafEvents s = mixLeafEvents t := by
  obtain ⟨regsS, memS, activeS, nextS⟩ := mix_enter_effect s liveS
  obtain ⟨regsT, memT, activeT, nextT⟩ := mix_enter_effect t liveT
  have init := (public_fragment (ops := mixEnterCode) (known := []) ⟨same.pc, by simp⟩
    (by decide +kernel) activeS activeT).1
  have pcEntry : (mixEntry s).rip = mixPC base 9 := by
    change (execute mixEnterCode s).rip = _
    rw [nextS, pc, mix_pc_add]
  have index : (mixEntry s).regs.get .rcx = 0#64 := by
    change (execute mixEnterCode s).regs.get .rcx = _
    rw [regsS, Regs.get_set_same]
  have keep (u : Cpu) (r : GPR) (regShape : (mixEntry u).regs = (u.regs.set .rsp (mixStack u)).set .rcx 0#64)
      (c : r ≠ .rcx) (p : r ≠ .rsp) : (mixEntry u).regs.get r = u.regs.get r := by
    rw [regShape, Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ p.symm]
  have entry : PublicRegisters [.rdi, .rsp, .rcx, .rdx, .rsi] (mixEntry s) (mixEntry t) := by
    refine ⟨by change (execute mixEnterCode s).rip = (execute mixEnterCode t).rip; rw [nextS, nextT, same.pc], ?_⟩
    intro r member
    change (execute mixEnterCode s).regs.get r = (execute mixEnterCode t).regs.get r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (keep s .rdi regsS (by decide) (by decide)).trans ((same.values .rdi (by simp)).trans (keep t .rdi regsT (by decide) (by decide)).symm)
    · rw [regsS, regsT, Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rsp),
        Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rsp), Regs.get_set_same, Regs.get_set_same]
      unfold mixStack
      rw [same.values .rsp (by simp)]
    · rw [regsS, regsT, Regs.get_set_same, Regs.get_set_same]
    · exact (keep s .rdx regsS (by decide) (by decide)).trans ((same.values .rdx (by simp)).trans (keep t .rdx regsT (by decide) (by decide)).symm)
    · exact (keep s .rsi regsS (by decide) (by decide)).trans ((same.values .rsi (by simp)).trans (keep t .rsi regsT (by decide) (by decide)).symm)
  obtain ⟨body, exit, readyS, readyT⟩ := mix_body_public base entry pcEntry index activeS activeT
    (by change ShiftRowsLiterals base (execute mixEnterCode s).mem; rw [memS]; exact a.rows)
    (by change ShiftRowsLiterals base (execute mixEnterCode t).mem; rw [memT]; exact b.rows)
    (by change RotationLiterals base (execute mixEnterCode s).mem; rw [memS]; exact a.rotations)
    (by change RotationLiterals base (execute mixEnterCode t).mem; rw [memT]; exact b.rotations)
    a.targets a.workspace b.workspace
    (by rw [keep s .rsi regsS (by decide) (by decide)]; exact fun i j => (a.keyOutside i j).data)
    (by rw [keep t .rsi regsT (by decide) (by decide)]; exact fun i j => (b.keyOutside i j).data)
  have after : PublicRegisters [.rsp] (mixRoundBody s) (mixRoundBody t) := by
    simpa only [mixRoundBody] using exit
  have left : (mixRoundBody s).ms = none := by simpa only [mixRoundBody] using readyS
  have right : (mixRoundBody t).ms = none := by simpa only [mixRoundBody] using readyT
  let zs := step mixStatus (mixRoundBody s)
  let zt := step mixStatus (mixRoundBody t)
  obtain ⟨regsS, _, liveZS, pcS⟩ := mix_status_effect (mixRoundBody s) left
  obtain ⟨regsT, _, liveZT, pcT⟩ := mix_status_effect (mixRoundBody t) right
  have stackZ : zs.regs.get .rsp = zt.regs.get .rsp := by
    change (step mixStatus (mixRoundBody s)).regs.get .rsp = (step mixStatus (mixRoundBody t)).regs.get .rsp
    rw [regsS, regsT, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact after.values .rsp (by simp)
  have pcZ : zs.rip = zt.rip := pcS.trans ((congrArg (· + 2#64) after.pc).trans pcT.symm)
  have zeroed : observations [mixStatus] (mixRoundBody s) = observations [mixStatus] (mixRoundBody t) :=
    (public_fragment (known := []) (ops := [mixStatus]) ⟨after.pc, by simp⟩ (by decide +kernel) liveZS liveZT).1
  have released := (public_fragment (known := []) (ops := [mixRelease]) ⟨pcZ, by simp⟩ (by decide +kernel)
    ((congrArg Cpu.ms (mix_release_effect zs liveZS)).trans liveZS)
    ((congrArg Cpu.ms (mix_release_effect zt liveZT)).trans liveZT))
  have tail : observations [⟨.ret, 1⟩] (step mixRelease zs) = observations [⟨.ret, 1⟩] (step mixRelease zt) := by
    have stack : (step mixRelease zs).regs.get .rsp = (step mixRelease zt).regs.get .rsp := by
      rw [mix_release_effect _ liveZS, mix_release_effect _ liveZT]
      change (zs.regs.set .rsp (zs.regs.get .rsp + 72#64)).get .rsp =
        (zt.regs.set .rsp (zt.regs.get .rsp + 72#64)).get .rsp
      rw [Regs.get_set_same, Regs.get_set_same, stackZ]
    have cursor : (step mixRelease zs).rip = (step mixRelease zt).rip := released.2.pc
    simp [observations, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, stack, cursor]
  have finish : observations mixLeaveCode (mixRoundBody s) = observations mixLeaveCode (mixRoundBody t) := by
    change observations ([mixStatus] ++ ([mixRelease] ++ [⟨.ret, 1⟩])) (mixRoundBody s) =
      observations ([mixStatus] ++ ([mixRelease] ++ [⟨.ret, 1⟩])) (mixRoundBody t)
    simp only [observations_append]
    exact congrArg₂ List.append zeroed (congrArg₂ List.append released.1 tail)
  exact congrArg₂ List.append (congrArg₂ List.append init body) finish

end Crypto.AES128CTR.X86_64
