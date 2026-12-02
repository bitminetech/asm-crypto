import Proofs.AES128CTR.X86CtrStageReplay
import Proofs.AES128CTR.X86CtrIteration
import Proofs.AES128CTR.X86EncryptPublicTrace

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (CTRIncrement)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted Readable Writable move move_effect)

set_option maxRecDepth 8192 in
theorem ctr_iteration_fragments_checked :
    checkFragment .xor 0x2c ctrEmptyCheck = true ∧
    checkFragment .xor 0x35 [ctrIndexReset] = true ∧
    checkFragment .xor 0x77 (ctrEncryptArguments ++ [ctrEncryptCall]) = true ∧
    checkFragment .xor 0x82 ctrCopySetup = true := by
  decide +kernel

def ctrBatchStartEvents (s : Cpu) : List Crypto.X86_64.Event :=
  observations ctrEmptyCheck s ++ observations [ctrIndexReset] (execute ctrEmptyCheck s)

def ctrIterationEvents (s : Cpu) (mode : CTRIncrement) : List Crypto.X86_64.Event :=
  let staged := ctrStaged s mode
  let encrypted := ctrCipherBatch s mode
  ((((ctrBatchStartEvents s ++ ctrStageEvents (ctrBatchStart s) mode 4) ++
    observations (ctrEncryptArguments ++ [ctrEncryptCall]) staged) ++ encrypt4Events (ctrEncryptEntry staged)) ++
    observations ctrCopySetup encrypted) ++ ctrCopyEvents (ctrIterationCopy s mode)

set_option maxRecDepth 8192 in
theorem ctr_batch_start_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (active : s.regs.get .r13 ≠ 0#64)
    (exit : canonical (ctrXorPC base 0xd9) = true) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrBatchStartEvents s) (ctrBatchStart s) ∧ (ctrBatchStartEvents s).length = 3 := by
  let tested := execute ctrEmptyCheck s
  obtain ⟨_, _, testedLive, testedPC⟩ := ctr_empty_check_effect base s live pc exit
  have guardData : DataGrants a ctrEmptyCheck s := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have guard := fragment_observed ctr_iteration_fragments_checked.1
    (pc.trans (xor_at base _)) code entry guardData testedLive
  have cursor : tested.rip = ctrXorPC base 0x35 := by rw [show tested.rip = _ from testedPC, if_neg active]
  have resetLive := (ctr_reset_index_effect tested testedLive).2.2.1
  have resetData : DataGrants a [ctrIndexReset] tested := ⟨⟨[], rfl, by simp⟩, True.intro⟩
  have reset := fragment_observed ctr_iteration_fragments_checked.2.1
    (cursor.trans (xor_at base _)) (guard.keeps_code entry code) entry resetData resetLive
  refine ⟨guard.append reset, ?_⟩
  simp only [ctrBatchStartEvents, List.length_append, observations_length, List.length_singleton]
  rfl

private theorem encrypt_call_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (allowed : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩) :
    DataGrants a (ctrEncryptArguments ++ [ctrEncryptCall]) s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], ?_, ?_⟩, True.intro⟩
  · change ctrAccesses (step (move .rsi .rsp) (step (move .rdi .rbx) s)) ctrEncryptCall = _
    rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
    simp (config := {decide := true}) [ctrAccesses, ctrEncryptCall, Crypto.HMACSHA256.X86_64.localAccesses, Regs.get_set_ne]
  · intro ev hit
    obtain rfl := List.mem_singleton.mp hit
    exact allowed

structure CtrIterationReplayAccess (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) : Prop where
  execute : CtrIterationAccess base s mode
  stage : ∀ j < 64, Writable a (atByte (s.regs.get .rsp) j)
  marker : ∀ j < 8, Readable a (atByte (ctrModeAddress s) j)
  call : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩
  copy : CtrCopyPermissions a (ctrIterationCopy s mode) (ctrCopyCount (ctrIterationCopy s mode))

set_option maxRecDepth 8192 in
private theorem copy_count_bounded (base : Val) (enc : Cpu) (live : enc.ms = none)
    (pc : enc.rip = ctrXorPC base 0x82) : ctrCopyCount (execute ctrCopySetup enc) ≤ 64 := by
  have args := (ctr_copy_setup_effect base enc live pc).1
  have count : (execute ctrCopySetup enc).regs.get .rcx = BitVec.ofNat 64 (ctrChunkSize enc) := by
    change (execute ctrCopySetup enc).regs.get .rcx = _
    rw [args, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ GPR.rcx),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.r13 ≠ GPR.rcx), Regs.get_set_same]
  have fits : ctrChunkSize enc ≤ 64 := Nat.min_le_left _ _
  unfold ctrCopyCount
  rwa [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def CtrIterationCipher (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (budget : Nat) : Prop :=
  let staged := ctrStaged s mode
  staged.ms = none → staged.rip = ctrXorPC base 0x77 → CtrCodeLoaded base (ctrEncryptEntry staged) →
    CtrNativeRun base a (ctrEncryptEntry staged) (encrypt4Events (ctrEncryptEntry staged)) (ctrCipherBatch s mode) ∧
      (encrypt4Events (ctrEncryptEntry staged)).length ≤ budget

attribute [local irreducible] ctrBatchStart ctrStageBatch ctrEncryptBatch ctrCopyChunk

set_option maxRecDepth 8192 in
theorem ctr_iteration_observed (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (cipherBudget : Nat)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationReplayAccess base a s mode)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) (cipher : CtrIterationCipher base a s mode cipherBudget) :
    CtrNativeRun base a s (ctrIterationEvents s mode) (runCtrIteration s mode) ∧
      (ctrIterationEvents s mode).length ≤ cipherBudget + 229 := by
  let start := ctrBatchStart s
  let staged := ctrStaged s mode
  let encrypted := ctrCipherBatch s mode
  obtain ⟨began, headSize⟩ := ctr_batch_start_observed base a s live pc access.execute.active access.execute.exit code entry
  obtain ⟨regs, mem, started, cursor⟩ := ctr_batch_start_effect base s live pc access.execute.active access.execute.exit
  have zero : start.regs.get .rcx = 0#64 := by rw [show start.regs = _ from regs, Regs.get_set_same]
  have stack : start.regs.get .rsp = s.regs.get .rsp := by
    rw [show start.regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rsp)]
  have mark : ctrModeAddress start = ctrModeAddress s := congrArg (· + 64#64) stack
  have marker : start.mem.readSize .q (ctrModeAddress start) = ctrModeWord mode := by
    rw [show start.mem = _ from mem, mark]
    exact access.execute.modeWord
  have writes (j : Nat) (h : j < 64) : Writable a (atByte (start.regs.get .rsp) j) := by
    rw [stack]
    exact access.stage j h
  have reads (j : Nat) (h : j < 8) : Readable a (atByte (ctrModeAddress start) j) := by
    rw [mark]
    exact access.marker j h
  obtain ⟨written, stageSize⟩ := ctr_stage_batch_observed base a start mode 4 (by decide) zero marker started cursor
    access.execute.stage writes reads (began.keeps_code entry code) entry
  have stagedRun : CtrNativeRun base a start (ctrStageEvents start mode 4) staged := written
  have front := began.append stagedRun
  have stagedEffect : CtrBatchResult base start staged mode 4 :=
    ctr_stage_batch_effect base start mode 4 (by decide) zero marker started cursor access.execute.stage
  have atCall : staged.rip = ctrXorPC base 0x77 := by rw [stagedEffect.pc, if_pos rfl]
  have grant : DataPermitted a ⟨true, staged.regs.get .rsp - 8#64, 8⟩ := by
    rw [stagedEffect.registers .rsp (by unfold ctrStageKeeps; decide), stack]
    exact access.call
  have args := ctr_encrypt_entry_effect base staged stagedEffect.live atCall access.execute.encrypt.target
  have calledLive : (ctrEncryptEntry staged).ms = none := (congrArg Cpu.ms args).trans stagedEffect.live
  have called := fragment_observed ctr_iteration_fragments_checked.2.2.1
    (atCall.trans (xor_at base _)) (front.keeps_code entry code) entry (encrypt_call_data a staged stagedEffect.live grant) calledLive
  have throughCall := front.append called
  obtain ⟨encryptedRun, cipherSize⟩ := cipher stagedEffect.live atCall (throughCall.keeps_code entry code)
  have throughCipher := throughCall.append encryptedRun
  have effect : CtrEncryptResult base staged encrypted :=
    ctr_encrypt_batch_effect base staged stagedEffect.live atCall access.execute.encrypt
  obtain ⟨_, _, copyLive, copyPC⟩ := ctr_copy_setup_effect base encrypted effect.live effect.pc
  have data : DataGrants a ctrCopySetup encrypted :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, True.intro⟩
  have prepared := fragment_observed ctr_iteration_fragments_checked.2.2.2
    (effect.pc.trans (xor_at base _)) (throughCipher.keeps_code entry code) entry data copyLive
  have ready : CtrNativeRun base a encrypted (observations ctrCopySetup encrypted) (ctrIterationCopy s mode) := prepared
  have before := throughCipher.append ready
  obtain ⟨done, copyLength⟩ := ctr_copy_chunk_observed base a (ctrIterationCopy s mode) copyLive copyPC
    access.execute.copy access.execute.word access.execute.byte access.copy (before.keeps_code entry code) entry
  have copied : ctrCopyCount (ctrIterationCopy s mode) ≤ 64 := by
    exact copy_count_bounded base encrypted effect.live effect.pc
  change (ctrStageEvents (ctrBatchStart s) mode 4).length ≤ 64 at stageSize
  refine ⟨before.append done, ?_⟩
  simp only [ctrIterationEvents, List.length_append, observations_length, headSize, copyLength,
    show (ctrEncryptArguments ++ [ctrEncryptCall]).length = 3 from rfl, show ctrCopySetup.length = 5 from rfl]
  omega

theorem ctr_iteration_native (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (cipherBudget : Nat)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationReplayAccess base a s mode)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) (cipher : CtrIterationCipher base a s mode cipherBudget) :
    ∃ events, CtrNativeRun base a s events (runCtrIteration s mode) ∧ events.length ≤ cipherBudget + 229 :=
  ⟨_, ctr_iteration_observed base a s mode cipherBudget live pc access code entry cipher⟩

theorem ctr_empty_check_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute ctrEmptyCheck s).ms = none) (liveT : (execute ctrEmptyCheck t).ms = none) :
    observations ctrEmptyCheck s = observations ctrEmptyCheck t :=
  public_final_instruction_of_live (known := []) (ops := ctrEmptyCheck.take 1)
    ⟨pc, by simp⟩ (by decide +kernel) liveS liveT (fun _ => rfl)

def ctrLoopPublicRegisters : List GPR := [.rsp, .rbx, .rbp, .r12, .r13]

private structure CtrStageLayout (base : Val) (s start : Cpu) (mode : CTRIncrement) : Prop where
  live : start.ms = none
  pc : start.rip = ctrXorPC base 0x37
  index : start.regs.get .rcx = 0#64
  marker : start.mem.readSize .q (ctrModeAddress start) = ctrModeWord mode
  registers : ∀ r, r ≠ .rcx → start.regs.get r = s.regs.get r

private theorem ctr_stage_layout (base : Val) (s : Cpu) (mode : CTRIncrement) (live : s.ms = none)
    (pc : s.rip = ctrXorPC base 0x2c) (access : CtrIterationAccess base s mode) :
    CtrStageLayout base s (ctrBatchStart s) mode := by
  obtain ⟨regs, mem, running, cursor⟩ := ctr_batch_start_effect base s live pc access.active access.exit
  have keep (r : GPR) (kept : r ≠ .rcx) : (ctrBatchStart s).regs.get r = s.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ kept.symm]
  refine ⟨running, cursor, by rw [regs, Regs.get_set_same], ?_, keep⟩
  unfold ctrModeAddress
  rw [show (ctrBatchStart s).mem = _ from mem, keep .rsp (by decide)]
  exact access.modeWord

set_option maxRecDepth 8192 in
private theorem ctr_encrypt_entry_public (base : Val) {s t : Cpu} (pc : s.rip = ctrXorPC base 0x77)
    (same : PublicRegisters [.rsp, .rbx] s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : CtrEncryptCallAccess base s) (b : CtrEncryptCallAccess base t) :
    observations (ctrEncryptArguments ++ [ctrEncryptCall]) s = observations (ctrEncryptArguments ++ [ctrEncryptCall]) t ∧
      encrypt4Events (ctrEncryptEntry s) = encrypt4Events (ctrEncryptEntry t) := by
  have prep (u : Cpu) (live : u.ms = none) :
      (execute ctrEncryptArguments u).ms = none ∧ (execute ctrEncryptArguments u).regs.get .rsp = u.regs.get .rsp := by
    change (step (move .rsi .rsp) (step (move .rdi .rbx) u)).ms = none ∧
      (step (move .rsi .rsp) (step (move .rdi .rbx) u)).regs.get .rsp = _
    rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
    exact ⟨live, by simp only [Regs.get_set_ne _ _ _ _ (by decide : .rsi ≠ GPR.rsp),
      Regs.get_set_ne _ _ _ _ (by decide : .rdi ≠ GPR.rsp)]⟩
  have stack := same.values .rsp (by simp)
  have keys := same.values .rbx (by simp)
  have call := direct_call_public (args := ctrEncryptArguments) 0x6e#64 same.pc (by decide +kernel)
    (prep s liveS).1 (prep t liveT).1 ((prep s liveS).2.trans (stack.trans (prep t liveT).2.symm))
  have left := ctr_encrypt_entry_effect base s liveS pc a.target
  have right := ctr_encrypt_entry_effect base t liveT (same.pc.symm.trans pc) b.target
  have ready : PublicRegisters encrypt4PublicRegisters (ctrEncryptEntry s) (ctrEncryptEntry t) := by
    refine ⟨(congrArg Cpu.rip left).trans (congrArg Cpu.rip right).symm, ?_⟩
    intro r member
    simp only [encrypt4PublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [left, right]
      simp only [Regs.get_set_same, stack]
    · rw [left, right]
      simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, keys]
    · rw [left, right]
      simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, stack]
  exact ⟨call, encrypt4_public_trace base ready (congrArg Cpu.rip left)
    ((congrArg Cpu.ms left).trans liveS) ((congrArg Cpu.ms right).trans liveT) a.leaf b.leaf⟩

set_option maxRecDepth 8192 in
theorem ctr_iteration_public (base : Val) (mode : CTRIncrement) {s t : Cpu}
    (same : PublicRegisters ctrLoopPublicRegisters s t) (pc : s.rip = ctrXorPC base 0x2c)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (a : CtrIterationAccess base s mode) (b : CtrIterationAccess base t mode) :
    ctrIterationEvents s mode = ctrIterationEvents t mode := by
  have pcT := same.pc.symm.trans pc
  have count := same.values .r13 (by simp [ctrLoopPublicRegisters])
  have stack := same.values .rsp (by simp [ctrLoopPublicRegisters])
  have keys := same.values .rbx (by simp [ctrLoopPublicRegisters])
  have source := same.values .rbp (by simp [ctrLoopPublicRegisters])
  have target := same.values .r12 (by simp [ctrLoopPublicRegisters])
  obtain ⟨_, _, guardS, branchS⟩ := ctr_empty_check_effect base s liveS pc a.exit
  obtain ⟨_, _, guardT, branchT⟩ := ctr_empty_check_effect base t liveT pcT b.exit
  have guard := ctr_empty_check_public same.pc guardS guardT
  have reset : observations [ctrIndexReset] (execute ctrEmptyCheck s) = observations [ctrIndexReset] (execute ctrEmptyCheck t) := by
    change [((execute ctrEmptyCheck s).rip, ctrIndexReset, [])] = [((execute ctrEmptyCheck t).rip, ctrIndexReset, [])]
    rw [branchS, branchT, count]
  have first := ctr_stage_layout base s mode liveS pc a
  have second := ctr_stage_layout base t mode liveT pcT b
  have start : PublicRegisters [.rsp, .rcx] (ctrBatchStart s) (ctrBatchStart t) := by
    refine ⟨first.pc.trans second.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [first.registers .rsp (by decide), second.registers .rsp (by decide)]; exact stack
    · exact first.index.trans second.index.symm
  have staged := ctr_stage_public base mode start 4 (by decide) first.pc first.index first.live second.live
    first.marker second.marker a.stage
  have stageS : CtrBatchResult base (ctrBatchStart s) (ctrStaged s mode) mode 4 :=
    ctr_stage_batch_effect base _ mode 4 (by decide) first.index first.marker first.live first.pc a.stage
  have stageT : CtrBatchResult base (ctrBatchStart t) (ctrStaged t mode) mode 4 :=
    ctr_stage_batch_effect base _ mode 4 (by decide) second.index second.marker second.live second.pc b.stage
  have keepS (r : GPR) (kept : ctrStageKeeps r) : (ctrStaged s mode).regs.get r = s.regs.get r :=
    (stageS.registers r kept).trans (first.registers r kept.2.1)
  have keepT (r : GPR) (kept : ctrStageKeeps r) : (ctrStaged t mode).regs.get r = t.regs.get r :=
    (stageT.registers r kept).trans (second.registers r kept.2.1)
  have atS : (ctrStaged s mode).rip = ctrXorPC base 0x77 := stageS.pc
  have atT : (ctrStaged t mode).rip = ctrXorPC base 0x77 := stageT.pc
  have cipherReady : PublicRegisters [.rsp, .rbx] (ctrStaged s mode) (ctrStaged t mode) := by
    refine ⟨atS.trans atT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [keepS .rsp (by unfold ctrStageKeeps; decide), keepT .rsp (by unfold ctrStageKeeps; decide)]; exact stack
    · rw [keepS .rbx (by unfold ctrStageKeeps; decide), keepT .rbx (by unfold ctrStageKeeps; decide)]; exact keys
  obtain ⟨call, encryption⟩ := ctr_encrypt_entry_public base atS cipherReady stageS.live stageT.live a.encrypt b.encrypt
  have cipherS : CtrEncryptResult base (ctrStaged s mode) (ctrCipherBatch s mode) :=
    ctr_encrypt_batch_effect base _ stageS.live atS a.encrypt
  have cipherT : CtrEncryptResult base (ctrStaged t mode) (ctrCipherBatch t mode) :=
    ctr_encrypt_batch_effect base _ stageT.live atT b.encrypt
  have remaining : (ctrCipherBatch s mode).regs.get .r13 = (ctrCipherBatch t mode).regs.get .r13 :=
    (cipherS.registers 3).trans ((keepS .r13 (by unfold ctrStageKeeps; decide)).trans
      (count.trans ((keepT .r13 (by unfold ctrStageKeeps; decide)).symm.trans (cipherT.registers 3).symm)))
  obtain ⟨regsS, _, copyS, cursorS⟩ := ctr_copy_setup_effect base (ctrCipherBatch s mode) cipherS.live cipherS.pc
  obtain ⟨regsT, _, copyT, cursorT⟩ := ctr_copy_setup_effect base (ctrCipherBatch t mode) cipherT.live cipherT.pc
  have setup := (public_fragment (ops := ctrCopySetup) (known := []) ⟨cipherS.pc.trans cipherT.pc.symm, by simp⟩
    (by decide +kernel) copyS copyT).1
  have size : ctrChunkSize (ctrCipherBatch s mode) = ctrChunkSize (ctrCipherBatch t mode) := by unfold ctrChunkSize; rw [remaining]
  have ready : PublicRegisters ctrCopyRegisters (ctrIterationCopy s mode) (ctrIterationCopy t mode) := by
    refine ⟨cursorS.trans cursorT.symm, ?_⟩
    intro r member
    simp only [ctrCopyRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    change (execute ctrCopySetup (ctrCipherBatch s mode)).regs.get r = (execute ctrCopySetup (ctrCipherBatch t mode)).regs.get r
    rw [regsS, regsT]
    rcases member with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same]
    · exact (cipherS.registers 1).trans ((keepS .rbp (by unfold ctrStageKeeps; decide)).trans
        (source.trans ((keepT .rbp (by unfold ctrStageKeeps; decide)).symm.trans (cipherT.registers 1).symm)))
    · exact (cipherS.registers 2).trans ((keepS .r12 (by unfold ctrStageKeeps; decide)).trans
        (target.trans ((keepT .r12 (by unfold ctrStageKeeps; decide)).symm.trans (cipherT.registers 2).symm)))
    · exact cipherS.stack.trans ((cipherReady.values .rsp (by simp)).trans cipherT.stack.symm)
    · rw [size]
  have copy := ctr_copy_public_trace base ready cursorS copyS copyT a.copy b.copy a.word a.byte
  have firstEvents : ctrBatchStartEvents s = ctrBatchStartEvents t := congrArg₂ List.append guard reset
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append firstEvents staged) call) encryption) setup) copy

end Crypto.AES128CTR.X86_64
