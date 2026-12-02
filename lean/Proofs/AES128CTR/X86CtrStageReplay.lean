import Proofs.AES128CTR.X86CtrCopyReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.Baseline (Authority)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted Readable Writable)

private theorem increment_data (a : Authority) (mode : CTRIncrement) (s : Cpu) : DataGrants a (incrementCode mode) s := by
  cases mode <;> repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

private theorem gate_data (a : Authority) (s : Cpu) (read : DataPermitted a ⟨false, ctrModeAddress s, 8⟩) :
    DataGrants a ctrIncrementGate s := by
  refine ⟨⟨[⟨false, ctrModeAddress s, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, ctrModeAddress]
  · intro ev hit
    obtain rfl := List.mem_singleton.mp hit
    exact read

set_option maxRecDepth 8192 in
theorem counter_stage_fragments_checked :
    checkFragment .xor 0x37 storeCounterCode = true ∧
    checkFragment .xor 0x4c ctrIncrementGate = true ∧
    checkFragment .xor 0x54 (incrementCode .full) = true ∧
    checkFragment .xor 0x5c [ctrFullJump] = true ∧
    checkFragment .xor 0x5e (incrementCode .low32) = true ∧
    checkFragment .xor 0x6f ctrStageLatch = true := by
  decide +kernel

def ctrIncrementEvents (s : Cpu) (mode : CTRIncrement) : List Crypto.X86_64.Event :=
  let selected := execute ctrIncrementGate s
  (observations ctrIncrementGate s ++ observations (incrementCode mode) selected) ++
    if mode = .full then observations [ctrFullJump] (execute (incrementCode mode) selected) else []

def ctrStageStepEvents (s : Cpu) (mode : CTRIncrement) : List Crypto.X86_64.Event :=
  let staged := execute storeCounterCode s
  (observations storeCounterCode s ++ ctrIncrementEvents staged mode) ++ observations ctrStageLatch (ctrIncrement staged mode)

def ctrStageEvents (s : Cpu) (mode : CTRIncrement) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => ctrStageEvents s mode n ++ ctrStageStepEvents (ctrStageBatch s mode n) mode

set_option maxRecDepth 8192 in
theorem ctr_increment_observed (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x4c)
    (marker : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (targets : CtrBatchTargets base) (rights : DataPermitted a ⟨false, ctrModeAddress s, 8⟩)
    (loaded : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrIncrementEvents s mode) (ctrIncrement s mode) ∧ (ctrIncrementEvents s mode).length ≤ 7 := by
  let selected := execute ctrIncrementGate s
  obtain ⟨_, _, active, cursor⟩ := ctr_increment_gate_effect base s mode live pc marker targets.low
  have gate := fragment_observed counter_stage_fragments_checked.2.1
    (pc.trans (xor_at base _)) loaded entry (gate_data a s rights) active
  cases mode with
  | full =>
    let stepped := execute (incrementCode .full) selected
    obtain ⟨_, _, running, pos, _⟩ := increment_full_effect selected active
    have next := fragment_observed counter_stage_fragments_checked.2.2.1
      (cursor.trans (xor_at base 0x54)) (gate.keeps_code entry loaded) entry (increment_data a .full selected) running
    have atJump : stepped.rip = ctrXorPC base 0x5c := by
      rw [show stepped.rip = _ from pos, show selected.rip = _ from cursor]
      exact ctr_pc_plus base 0x54 8
    have front := gate.append next
    have jump := ctr_full_jump_effect base stepped running atJump targets.incremented
    have jumpLive : (execute [ctrFullJump] stepped).ms = none := by
      change (step ctrFullJump stepped).ms = _
      rw [jump]
      exact running
    have data : DataGrants a [ctrFullJump] stepped := ⟨⟨[], rfl, by simp⟩, True.intro⟩
    have finished := fragment_observed counter_stage_fragments_checked.2.2.2.1
      (atJump.trans (xor_at base _)) (front.keeps_code entry loaded) entry data jumpLive
    exact ⟨front.append finished, by
      simp only [ctrIncrementEvents, if_true, List.length_append, observations_length]
      decide⟩
  | low32 =>
    obtain ⟨_, _, running, _, _⟩ := increment_low32_effect selected active
    have next := fragment_observed counter_stage_fragments_checked.2.2.2.2.1
      (cursor.trans (xor_at base 0x5e)) (gate.keeps_code entry loaded) entry (increment_data a .low32 selected) running
    refine ⟨?_, ?_⟩
    · simpa only [ctrIncrementEvents, show CTRIncrement.low32 ≠ .full by decide, if_false, List.append_nil] using gate.append next
    · simp only [ctrIncrementEvents, show CTRIncrement.low32 ≠ .full by decide, if_false, List.append_nil, List.length_append, observations_length]
      decide

set_option maxRecDepth 8192 in
theorem ctr_stage_step_observed (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (i : Fin 4)
    (index : s.regs.get .rcx = BitVec.ofNat 64 (16 * i.val))
    (marker : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x37) (targets : CtrBatchTargets base)
    (writes : ∀ half : Fin 2, DataPermitted a ⟨true, counterDestination s + BitVec.ofNat 64 (8 * half.val), 8⟩)
    (read : DataPermitted a ⟨false, ctrModeAddress s, 8⟩)
    (loaded : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrStageStepEvents s mode) (ctrStageStep s mode) ∧ (ctrStageStepEvents s mode).length ≤ 16 := by
  let staged := execute storeCounterCode s
  let advanced := ctrIncrement staged mode
  obtain ⟨mem, _, cursor, running, stack, count, _⟩ := store_counter_effect s live
  have stagedRun := fragment_observed counter_stage_fragments_checked.1
    (pc.trans (xor_at base _)) loaded entry (store_counter_data a s live writes) running
  have atGate : staged.rip = ctrXorPC base 0x4c := by rw [show staged.rip = _ from cursor, pc]; exact ctr_pc_plus base 0x37 21
  have markerWord := (staged_mode_word s staged i index stack mem).trans marker
  have modeRead : DataPermitted a ⟨false, ctrModeAddress staged, 8⟩ := by
    have same : ctrModeAddress staged = ctrModeAddress s := by unfold ctrModeAddress; rw [stack]
    rw [same]
    exact read
  obtain ⟨ranInc, updatesSize⟩ := ctr_increment_observed base a staged mode running atGate markerWord targets modeRead
    (stagedRun.keeps_code entry loaded) entry
  obtain ⟨_, regs, _, incLive, incPC⟩ :=
    ctr_increment_effect base staged mode running atGate markerWord targets.low targets.incremented
  have nextIndex : advanced.regs.get .rcx = BitVec.ofNat 64 (16 * i.val) :=
    (regs .rcx (by decide) (by decide) (by decide)).trans (count.trans index)
  have front := stagedRun.append ranInc
  have data : DataGrants a ctrStageLatch advanced :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have latchLive := (ctr_stage_latch_effect base advanced i incLive incPC nextIndex targets.repeatStage).2.2.1
  have repeatRun := fragment_observed counter_stage_fragments_checked.2.2.2.2.2
    (incPC.trans (xor_at base _)) (front.keeps_code entry loaded) entry data latchLive
  refine ⟨front.append repeatRun, ?_⟩
  simp only [ctrStageStepEvents, List.length_append, observations_length, show storeCounterCode.length = 6 from rfl,
    show ctrStageLatch.length = 3 from rfl]
  exact Nat.add_le_add_right (Nat.add_le_add_left updatesSize 6) 3

set_option maxRecDepth 8192 in
theorem ctr_stage_batch_observed (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (n : Nat) (bound : n ≤ 4)
    (index : s.regs.get .rcx = 0#64) (marker : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x37) (targets : CtrBatchTargets base)
    (writes : ∀ j < 64, Writable a (atByte (s.regs.get .rsp) j))
    (read : ∀ j < 8, Readable a (atByte (ctrModeAddress s) j))
    (loaded : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrStageEvents s mode n) (ctrStageBatch s mode n) ∧ (ctrStageEvents s mode n).length ≤ 16 * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let prior := ctrStageBatch s mode n
    let slot : Fin 4 := ⟨n, by omega⟩
    obtain ⟨front, earlier⟩ := ih (by omega)
    have compared := ctr_stage_batch_effect base s mode n (by omega) index marker live pc targets
    have atStore : prior.rip = ctrXorPC base 0x37 := by rw [compared.pc, if_neg (by omega : n ≠ 4)]
    have stack : prior.regs.get .rsp = s.regs.get .rsp := compared.registers .rsp (by unfold ctrStageKeeps; decide)
    have canStore (half : Fin 2) : DataPermitted a ⟨true, counterDestination prior + BitVec.ofNat 64 (8 * half.val), 8⟩ := by
      rintro _ ⟨j, limit, rfl⟩
      change j < 8 at limit
      unfold counterDestination
      rw [stack, compared.index, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact writes _ (by have := half.isLt; omega)
    have canRead : DataPermitted a ⟨false, ctrModeAddress prior, 8⟩ := by
      rintro _ ⟨j, limit, rfl⟩
      unfold ctrModeAddress
      rw [stack]
      exact read j limit
    obtain ⟨replay, len⟩ := ctr_stage_step_observed base a prior mode slot compared.index compared.modeWord compared.live atStore
      targets canStore canRead (front.keeps_code entry loaded) entry
    refine ⟨front.append replay, ?_⟩
    change (ctrStageStepEvents (ctrStageBatch s mode n) mode).length ≤ 16 at len
    rw [ctrStageEvents, List.length_append, Nat.mul_succ]
    omega

theorem ctr_stage_batch_native (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (n : Nat) (bound : n ≤ 4)
    (index : s.regs.get .rcx = 0#64) (marker : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x37) (targets : CtrBatchTargets base)
    (writes : ∀ j < 64, Writable a (atByte (s.regs.get .rsp) j))
    (read : ∀ j < 8, Readable a (atByte (ctrModeAddress s) j))
    (loaded : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (ctrStageBatch s mode n) ∧ events.length ≤ 16 * n :=
  ⟨_, ctr_stage_batch_observed base a s mode n bound index marker live pc targets writes read loaded entry⟩

private theorem increment_public (base : Val) (mode : CTRIncrement) {s t : Cpu} (same : PublicRegisters [.rsp] s t)
    (pc : s.rip = ctrXorPC base 0x4c) (liveS : s.ms = none) (liveT : t.ms = none)
    (wordS : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (wordT : t.mem.readSize .q (ctrModeAddress t) = ctrModeWord mode) (targets : CtrBatchTargets base) :
    ctrIncrementEvents s mode = ctrIncrementEvents t mode := by
  let cmp := ctrIncrementGate.head (by decide)
  have address : ctrAccesses s cmp = ctrAccesses t cmp :=
    public_accesses same cmp (operation_checked (by decide +kernel)) (by decide +kernel)
  have first : (step cmp s).rip = (step cmp t).rip := by
    rw [show step cmp s = _ from mode_compare s liveS, show step cmp t = _ from mode_compare t liveT]
    change s.rip + 6#64 = t.rip + 6#64
    rw [same.pc]
  have gate : observations ctrIncrementGate s = observations ctrIncrementGate t := by
    change [(s.rip, cmp, (ctrAccesses s cmp).getD []), ((step cmp s).rip, _, [])] =
      [(t.rip, cmp, (ctrAccesses t cmp).getD []), ((step cmp t).rip, _, [])]
    rw [same.pc, address, first]
  obtain ⟨_, _, activeS, nextS⟩ := ctr_increment_gate_effect base s mode liveS pc wordS targets.low
  obtain ⟨_, _, activeT, nextT⟩ := ctr_increment_gate_effect base t mode liveT (same.pc.symm.trans pc) wordT targets.low
  have ready : PublicRegisters [] (execute ctrIncrementGate s) (execute ctrIncrementGate t) := ⟨nextS.trans nextT.symm, by simp⟩
  cases mode
  · have goS := (increment_full_effect _ activeS).2.2.1
    have goT := (increment_full_effect _ activeT).2.2.1
    obtain ⟨body, done⟩ := public_fragment (ops := incrementCode .full) ready (by decide +kernel) goS goT
    have jump : observations [ctrFullJump] (execute (incrementCode .full) (execute ctrIncrementGate s)) =
      observations [ctrFullJump] (execute (incrementCode .full) (execute ctrIncrementGate t)) := by
      change [((execute (incrementCode .full) (execute ctrIncrementGate s)).rip, ctrFullJump, [])] =
        [((execute (incrementCode .full) (execute ctrIncrementGate t)).rip, ctrFullJump, [])]
      rw [done.pc]
    exact congrArg₂ List.append (congrArg₂ List.append gate body) jump
  · have goS := (increment_low32_effect _ activeS).2.2.1
    have goT := (increment_low32_effect _ activeT).2.2.1
    have body := (public_fragment (ops := incrementCode .low32) ready (by decide +kernel) goS goT).1
    simp only [ctrIncrementEvents, show CTRIncrement.low32 ≠ .full by decide, if_false, List.append_nil, gate, body]

set_option maxRecDepth 8192 in
private theorem stage_step_public (base : Val) (mode : CTRIncrement) (i : Fin 4) {s t : Cpu}
    (same : PublicRegisters [.rsp, .rcx] s t) (pc : s.rip = ctrXorPC base 0x37)
    (indexS : s.regs.get .rcx = BitVec.ofNat 64 (16 * i.val)) (liveS : s.ms = none) (liveT : t.ms = none)
    (markerS : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (markerT : t.mem.readSize .q (ctrModeAddress t) = ctrModeWord mode) (targets : CtrBatchTargets base) :
    ctrStageStepEvents s mode = ctrStageStepEvents t mode := by
  let left := execute storeCounterCode s
  let right := execute storeCounterCode t
  have pcT := same.pc.symm.trans pc
  have idxT := (same.values .rcx (by simp)).symm.trans indexS
  obtain ⟨memS, _, locS, goS, stackS, countS, _⟩ := store_counter_effect s liveS
  obtain ⟨memT, _, locT, goT, stackT, countT, _⟩ := store_counter_effect t liveT
  obtain ⟨stores, next⟩ := public_fragment (ops := storeCounterCode) same (by decide +kernel) goS goT
  have gateS : left.rip = ctrXorPC base 0x4c := by rw [show left.rip = _ from locS, pc, ctr_pc_plus]
  have gateT : right.rip = ctrXorPC base 0x4c := by rw [show right.rip = _ from locT, pcT, ctr_pc_plus]
  have wordS := (staged_mode_word s left i indexS stackS memS).trans markerS
  have wordT := (staged_mode_word t right i idxT stackT memT).trans markerT
  have increment := increment_public base mode (next.restrict (by simp)) gateS goS goT wordS wordT targets
  obtain ⟨_, regsS, _, incS, posS⟩ := ctr_increment_effect base left mode goS gateS wordS targets.low targets.incremented
  obtain ⟨_, regsT, _, incT, posT⟩ := ctr_increment_effect base right mode goT gateT wordT targets.low targets.incremented
  have ixS := (regsS .rcx (by decide) (by decide) (by decide)).trans (countS.trans indexS)
  have ixT := (regsT .rcx (by decide) (by decide) (by decide)).trans (countT.trans idxT)
  have lastS := (ctr_stage_latch_effect base (ctrIncrement left mode) i incS posS ixS targets.repeatStage).2.2.1
  have lastT := (ctr_stage_latch_effect base (ctrIncrement right mode) i incT posT ixT targets.repeatStage).2.2.1
  have latch : observations ctrStageLatch (ctrIncrement left mode) = observations ctrStageLatch (ctrIncrement right mode) :=
    public_final_instruction_of_live (known := []) (ops := ctrStageLatch.take 2) ⟨posS.trans posT.symm, by simp⟩
      (by decide +kernel) lastS lastT (fun _ => rfl)
  exact congrArg₂ List.append (congrArg₂ List.append stores increment) latch

set_option maxRecDepth 8192 in
theorem ctr_stage_public (base : Val) (mode : CTRIncrement) {s t : Cpu} (same : PublicRegisters [.rsp, .rcx] s t)
    (n : Nat) (bound : n ≤ 4) (pc : s.rip = ctrXorPC base 0x37) (zero : s.regs.get .rcx = 0#64)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (markerS : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (markerT : t.mem.readSize .q (ctrModeAddress t) = ctrModeWord mode) (targets : CtrBatchTargets base) :
    ctrStageEvents s mode n = ctrStageEvents t mode n := by
  have pcT := same.pc.symm.trans pc
  have zeroT := (same.values .rcx (by simp)).symm.trans zero
  induction n with
  | zero => rfl
  | succ n ih =>
    have small : n ≤ 4 := by omega
    let slot : Fin 4 := ⟨n, by omega⟩
    have left := ctr_stage_batch_effect base s mode n small zero markerS liveS pc targets
    have right := ctr_stage_batch_effect base t mode n small zeroT markerT liveT pcT targets
    have next : PublicRegisters [.rsp, .rcx] (ctrStageBatch s mode n) (ctrStageBatch t mode n) := by
      refine ⟨left.pc.trans right.pc.symm, ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [left.registers .rsp (by unfold ctrStageKeeps; decide), right.registers .rsp (by unfold ctrStageKeeps; decide)]
        exact same.values .rsp (by simp)
      · exact left.index.trans right.index.symm
    have atStore : (ctrStageBatch s mode n).rip = ctrXorPC base 0x37 := by rw [left.pc, if_neg (by omega : n ≠ 4)]
    exact congrArg₂ List.append (ih small) (stage_step_public base mode slot next atStore left.index left.live right.live
      left.modeWord right.modeWord targets)

end Crypto.AES128CTR.X86_64
