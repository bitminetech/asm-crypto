import Proofs.AES128CTR.RISCV64CtrStageReplay
import Proofs.AES128CTR.RISCV64CtrLoop
import Proofs.AES128CTR.RISCV64EncryptReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ChaCha20 (atByte)

set_option maxRecDepth 8192 in
theorem ctr_iteration_fragments_checked :
    checkFragment .xor 0xba [ctrEmptyCheck] = true ∧
    checkFragment .xor 0xbe [ctrIndexReset] = true ∧
    checkFragment .xor 0x170 (ctrEncryptArgs ++ [ctrEncryptCall]) = true ∧
    checkFragment .xor 0x178 (ctrCopyPrepare ++ [ctrCopySelect]) = true ∧
    checkFragment .xor 0x182 [ctrCopyCap] = true ∧
    checkFragment .xor 0x184 ctrCopyReduce = true := by
  decide +kernel

private def startEvents (s : CPU) : List (List Access) :=
  observations [ctrEmptyCheck] s ++ observations [ctrIndexReset] (ctrEmptyCheck.step s)

private def copyChoiceEvents (s : CPU) : List (List Access) :=
  let ready := runDecoded ctrCopyPrepare s
  let choice := ctrCopySelect.step ready
  observations (ctrCopyPrepare ++ [ctrCopySelect]) s ++
    if choice.pc = ready.pc + 6#64 then [] else observations [ctrCopyCap] choice

private def copySetupEvents (s : CPU) : List (List Access) :=
  copyChoiceEvents s ++ observations ctrCopyReduce (ctrCopyChoose (runDecoded ctrCopyPrepare s))

def iterationEvents (s : CPU) : List (List Access) :=
  let staged := ctrStaged s
  let entry := ctrEncryptEntry staged
  (((((startEvents s ++ stageBatchEvents (ctrBatchStart s) 4) ++ observations (ctrEncryptArgs ++ [ctrEncryptCall]) staged) ++
    encryptEvents entry) ++ copySetupEvents (ctrCipherBatch s)) ++ copyChunkEvents (ctrIterationCopy s))

private theorem ctr_start_native (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (active : s.reg 20#5 ≠ 0#64) (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (startEvents s) (ctrBatchStart s) ∧ (startEvents s).length = 2 := by
  let checked := ctrEmptyCheck.step s
  have data : DataGrants [ctrEmptyCheck] s := ⟨rfl, True.intro⟩
  have guard := fragment_observed ctr_iteration_fragments_checked.1
    (pc.trans (xor_at base _)) loaded entry data
  have atReset : checked.pc = ctrXorPC base 0xbe := by
    change (ctrEmptyCheck.step s).pc = _
    rw [ctr_empty_check_effect base s pc, if_neg active]
  have tailData : DataGrants [ctrIndexReset] checked := ⟨rfl, True.intro⟩
  have reset := fragment_observed ctr_iteration_fragments_checked.2.1
    (atReset.trans (xor_at base _)) (guard.keeps_code loaded) (guard.keeps_exec entry) tailData
  exact ⟨guard.append reset, by simp only [startEvents, List.length_append, observations_length, List.length_singleton]⟩

private theorem copy_select_pc (base : BitVec 64) (s : CPU) (limit : s.reg 5#5 = 64#64) (pc : s.pc = ctrXorPC base 0x17e) :
    (ctrCopySelect.step s).pc = ctrXorPC base (if (s.reg 20#5).toNat < 64 then 0x184 else 0x182) := by
  change (if (s.reg 20#5).ult (s.reg 5#5) then {s with pc := s.pc + 6#64} else s.advance 4).pc = _
  simp only [limit, BitVec.ult, show (64#64).toNat = 64 from rfl, decide_eq_true_eq]
  split
  · rw [pc, ctr_pc_plus]
  · rw [Crypto.RISCV64.pc_advance, pc, ctr_pc_plus]

set_option maxRecDepth 8192 in
theorem ctr_copy_setup_native (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x178)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (copySetupEvents s) (ctrCopySetup s) ∧ (copySetupEvents s).length ≤ 6 := by
  let prepared := runDecoded ctrCopyPrepare s
  let choice := ctrCopySelect.step prepared
  let chosen := ctrCopyChoose prepared
  have data : DataGrants (ctrCopyPrepare ++ [ctrCopySelect]) s := ⟨rfl, rfl, rfl, True.intro⟩
  have front := fragment_observed ctr_iteration_fragments_checked.2.2.2.1
    (pc.trans (xor_at base _)) loaded entry data
  rw [run_append] at front
  have initial : CtrNativeRun base s (observations (ctrCopyPrepare ++ [ctrCopySelect]) s) choice := front
  have preparedShape : prepared = _ := copy_prepare_effect s
  have limit : prepared.reg 5#5 = 64#64 := by rw [preparedShape]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have atSelect : prepared.pc = ctrXorPC base 0x17e := by
    rw [preparedShape, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, ctr_pc_plus]
  have branch : choice.pc = _ := copy_select_pc base prepared limit atSelect
  have fallthrough : prepared.pc + 6#64 = ctrXorPC base 0x184 := by rw [atSelect, ctr_pc_plus]
  have shape : chosen = if choice.pc = prepared.pc + 6#64 then choice else ctrCopyCap.step choice := rfl
  have cap : CtrNativeRun base s (copyChoiceEvents s) chosen ∧ (copyChoiceEvents s).length ≤ 4 ∧ chosen.pc = ctrXorPC base 0x184 := by
    by_cases short : (prepared.reg 20#5).toNat < 64
    · have jumped : choice.pc = ctrXorPC base 0x184 := by rw [branch, if_pos short]
      have skip : choice.pc = prepared.pc + 6#64 := jumped.trans fallthrough.symm
      rw [shape, if_pos skip, copyChoiceEvents, if_pos skip, List.append_nil]
      exact ⟨initial, by rw [observations_length]; decide, jumped⟩
    · have moved : choice.pc = ctrXorPC base 0x182 := by rw [branch, if_neg short]
      have apart : ctrXorPC base 0x182 ≠ ctrXorPC base 0x184 := by
        unfold ctrXorPC
        intro h
        exact (by decide : BitVec.ofNat 64 (ctrXorOffset + 0x182) ≠ BitVec.ofNat 64 (ctrXorOffset + 0x184))
          ((BitVec.add_right_inj base).mp h)
      have capData : DataGrants [ctrCopyCap] choice := ⟨rfl, True.intro⟩
      have fixed := fragment_observed ctr_iteration_fragments_checked.2.2.2.2.1
        (moved.trans (xor_at base _)) (initial.keeps_code loaded) (initial.keeps_exec entry) capData
      have take : ¬choice.pc = prepared.pc + 6#64 := fun eq => apart (moved.symm.trans (eq.trans fallthrough))
      rw [shape, if_neg take, copyChoiceEvents, if_neg take]
      refine ⟨initial.append fixed, by simp only [List.length_append, observations_length]; decide, ?_⟩
      rw [Op.linear_pc _ rfl, moved, ctr_pc_plus]
      rfl
  obtain ⟨before, midLength, atReduce⟩ := cap
  have reduceData : DataGrants ctrCopyReduce chosen := ⟨rfl, rfl, True.intro⟩
  have reduced := fragment_observed ctr_iteration_fragments_checked.2.2.2.2.2
    (atReduce.trans (xor_at base _)) (before.keeps_code loaded) (before.keeps_exec entry) reduceData
  exact ⟨before.append reduced, by
    simp only [copySetupEvents, List.length_append, observations_length, show ctrCopyReduce.length = 2 by rfl]
    omega⟩

structure CtrIterationReplayAccess (base : BitVec 64) (s : CPU) : Prop where
  execute : CtrIterationAccess s
  stage : ∀ i < 64, s.mem.canWrite (atByte (s.reg 2#5) i) 1 = true
  copy : ∀ {events}, CtrNativeRun base s events (ctrIterationCopy s) → CtrChunkPermissions (ctrIterationCopy s)

private theorem run_encrypt_entry (s : CPU) :
    runDecoded (ctrEncryptArgs ++ [ctrEncryptCall]) s = ctrEncryptEntry s := by
  rw [run_append]
  rfl

def CtrIterationCipher (base : BitVec 64) (s : CPU) (budget : Nat) : Prop :=
  ∀ {events}, CtrNativeRun base s events (ctrEncryptEntry (ctrStaged s)) →
  (ctrStaged s).pc = ctrXorPC base 0x170 → CtrCodeLoaded base (ctrStaged s).mem → CodeExecutable base (ctrStaged s) →
    CtrNativeRun base (ctrEncryptEntry (ctrStaged s)) (encryptEvents (ctrEncryptEntry (ctrStaged s))) (ctrCipherBatch s) ∧
      (encryptEvents (ctrEncryptEntry (ctrStaged s))).length ≤ budget

set_option maxRecDepth 8192 in
theorem ctr_iteration_observed (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (aligned : base.toNat % 2 = 0) (access : CtrIterationReplayAccess base s)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (cipherBudget : Nat) (cipher : CtrIterationCipher base s cipherBudget) :
    CtrNativeRun base s (iterationEvents s) (runCtrIteration s) ∧
      (iterationEvents s).length ≤ cipherBudget + 186 + 11 * (ctrCopyCount (ctrIterationCopy s) / 8) +
        10 * (ctrCopyCount (ctrIterationCopy s) % 8) := by
  let start := ctrBatchStart s
  let staged := ctrStaged s
  let encrypted := ctrCipherBatch s
  obtain ⟨began, headLength⟩ := ctr_start_native base s pc access.execute.active loaded entry
  obtain ⟨zero, mem, cursor, regs⟩ := ctr_batch_start_effect base s pc access.execute.active
  have permissions (i : Nat) (h : i < 64) : start.mem.canWrite (atByte (start.reg 2#5) i) 1 = true := by
    rw [show start.mem = _ from mem, show start.reg 2#5 = _ from regs 2#5 (by decide)]
    exact access.stage i h
  obtain ⟨wrote, stageSize⟩ := ctr_stage_batch_observed base start 4 (by decide) zero cursor permissions
    (began.keeps_code loaded) (began.keeps_exec entry)
  have stageLength : (stageBatchEvents start 4).length ≤ 172 := stageSize
  have stagedRun : CtrNativeRun base start (stageBatchEvents start 4) staged := wrote
  have front := began.append stagedRun
  have batch : CtrBatchResult base start staged 4 := ctr_stage_batch_effect base start 4 (by decide) zero cursor
  have atCall : staged.pc = ctrXorPC base 0x170 := by rw [batch.pc, if_pos rfl]
  have data : DataGrants (ctrEncryptArgs ++ [ctrEncryptCall]) staged := ⟨rfl, rfl, rfl, True.intro⟩
  have called := fragment_observed ctr_iteration_fragments_checked.2.2.1
    (atCall.trans (xor_at base _)) (front.keeps_code loaded) (front.keeps_exec entry) data
  rw [run_encrypt_entry] at called
  have throughCall := front.append called
  obtain ⟨cipherRun, cipherSize⟩ := cipher throughCall atCall (front.keeps_code loaded) (front.keeps_exec entry)
  have throughCipher := throughCall.append cipherRun
  change (encryptEvents (ctrEncryptEntry staged)).length ≤ cipherBudget at cipherSize
  have effect := ctr_encrypt_batch_effect base staged atCall aligned access.execute.encrypt
  obtain ⟨prepared, prepLength⟩ := ctr_copy_setup_native base encrypted effect.pc
    (throughCipher.keeps_code loaded) (throughCipher.keeps_exec entry)
  have ready : CtrNativeRun base encrypted (copySetupEvents encrypted) (ctrIterationCopy s) := prepared
  have before := throughCipher.append ready
  have setup := ctr_copy_setup_effect base encrypted effect.pc
  obtain ⟨done, copyLength⟩ := ctr_copy_chunk_observed base (ctrIterationCopy s) setup.2.2.2.2.1 access.execute.copy (access.copy before)
    (before.keeps_code loaded) (before.keeps_exec entry)
  refine ⟨before.append done, ?_⟩
  simp only [iterationEvents, List.length_append, headLength, observations_length,
    show (ctrEncryptArgs ++ [ctrEncryptCall]).length = 3 by rfl, copyLength]
  change 2 + (stageBatchEvents start 4).length + 3 + (encryptEvents (ctrEncryptEntry staged)).length +
    (copySetupEvents encrypted).length + _ ≤ _
  omega

theorem ctr_iteration_native (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (aligned : base.toNat % 2 = 0) (access : CtrIterationReplayAccess base s)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (cipherBudget : Nat) (cipher : CtrIterationCipher base s cipherBudget) :
    ∃ events, CtrNativeRun base s events (runCtrIteration s) ∧
      events.length ≤ cipherBudget + 186 + 11 * (ctrCopyCount (ctrIterationCopy s) / 8) +
        10 * (ctrCopyCount (ctrIterationCopy s) % 8) :=
  ⟨_, ctr_iteration_observed base s pc aligned access loaded entry cipherBudget cipher⟩

def ctrLoopPublicRegisters : List Reg := [0#5, 2#5, 9#5, 18#5, 19#5, 20#5, 21#5]

private theorem batch_public {s t : CPU} (same : PublicFlow ctrLoopPublicRegisters s t) :
    startEvents s = startEvents t ∧ PublicFlow stagePublicRegisters (ctrBatchStart s) (ctrBatchStart t) := by
  have first := public_fragment (ops := [ctrEmptyCheck]) (selected := ctrLoopPublicRegisters) (by decide +kernel) same
  have next := public_fragment (ops := [ctrIndexReset]) (selected := stagePublicRegisters) (by decide +kernel) first.2
  exact ⟨congrArg₂ List.append first.1 next.1, next.2⟩

private def copyChoicePublicRegisters : List Reg := 5#5 :: 6#5 :: ctrLoopPublicRegisters

set_option maxRecDepth 8192 in
private theorem copy_choice_public {s t : CPU} (same : PublicFlow ctrLoopPublicRegisters s t) :
    copyChoiceEvents s = copyChoiceEvents t ∧
    PublicFlow copyChoicePublicRegisters (ctrCopyChoose (runDecoded ctrCopyPrepare s)) (ctrCopyChoose (runDecoded ctrCopyPrepare t)) := by
  let readyS := runDecoded ctrCopyPrepare s
  let readyT := runDecoded ctrCopyPrepare t
  let choiceS := ctrCopySelect.step readyS
  let choiceT := ctrCopySelect.step readyT
  have prepare := public_fragment (ops := ctrCopyPrepare) (selected := copyChoicePublicRegisters) (by decide +kernel) same
  have branch := public_fragment (ops := [ctrCopySelect]) (selected := copyChoicePublicRegisters) (by decide +kernel) prepare.2
  have chosen : PublicFlow copyChoicePublicRegisters choiceS choiceT := branch.2
  have first : observations (ctrCopyPrepare ++ [ctrCopySelect]) s = observations (ctrCopyPrepare ++ [ctrCopySelect]) t := by
    rw [observations_append, observations_append]
    exact congrArg₂ List.append prepare.1 branch.1
  have agree : (choiceS.pc = readyS.pc + 6#64) ↔ (choiceT.pc = readyT.pc + 6#64) := by
    rw [chosen.pc, prepare.2.pc]
  by_cases skips : (ctrCopySelect.step (runDecoded ctrCopyPrepare s)).pc = (runDecoded ctrCopyPrepare s).pc + 6#64
  · have skipT : (ctrCopySelect.step (runDecoded ctrCopyPrepare t)).pc = (runDecoded ctrCopyPrepare t).pc + 6#64 := agree.mp skips
    simp only [copyChoiceEvents, ctrCopyChoose, if_pos skips, if_pos skipT, List.append_nil]
    exact ⟨first, chosen⟩
  · have capT : ¬(ctrCopySelect.step (runDecoded ctrCopyPrepare t)).pc = (runDecoded ctrCopyPrepare t).pc + 6#64 :=
      fun h => skips (agree.mpr h)
    have cap := public_fragment (ops := [ctrCopyCap]) (selected := copyChoicePublicRegisters) (by decide +kernel) chosen
    simp only [copyChoiceEvents, ctrCopyChoose, if_neg skips, if_neg capT]
    exact ⟨congrArg₂ List.append first cap.1, cap.2⟩

set_option maxRecDepth 8192 in
private theorem copy_setup_public (base : BitVec 64) {s t : CPU} (same : PublicFlow ctrLoopPublicRegisters s t)
    (pc : s.pc = ctrXorPC base 0x178) :
    copySetupEvents s = copySetupEvents t ∧ PublicFlow copyPublicRegisters (ctrCopySetup s) (ctrCopySetup t) := by
  have selection := copy_choice_public same
  have reduce := public_fragment (ops := ctrCopyReduce) (selected := []) (by decide +kernel) selection.2
  obtain ⟨chunkS, countS, bufferS, _, posS, keptS⟩ := ctr_copy_setup_effect base s pc
  obtain ⟨chunkT, countT, bufferT, _, posT, keptT⟩ := ctr_copy_setup_effect base t (same.pc.symm.trans pc)
  have count := same.regs 20#5 (by simp [ctrLoopPublicRegisters])
  have chunk : ctrChunkSize s = ctrChunkSize t := congrArg (fun p : BitVec 64 => min 64 p.toNat) count
  have kept (r : Reg) (member : r ∈ ctrLoopPublicRegisters) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5) (d : r ≠ 20#5) :
      (ctrCopySetup s).reg r = (ctrCopySetup t).reg r := by
    rw [keptS r a b c d, keptT r a b c d]
    exact same.regs r member
  refine ⟨congrArg₂ List.append selection.1 reduce.1, posS.trans posT.symm, ?_⟩
  intro r member
  simp only [copyPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact kept _ (by simp [ctrLoopPublicRegisters]) (by decide) (by decide) (by decide) (by decide)
  · rw [chunkS, chunkT, chunk]
  · rw [bufferS, bufferT, same.regs 2#5 (by simp [ctrLoopPublicRegisters])]
  · exact kept _ (by simp [ctrLoopPublicRegisters]) (by decide) (by decide) (by decide) (by decide)
  · exact kept _ (by simp [ctrLoopPublicRegisters]) (by decide) (by decide) (by decide) (by decide)
  · exact kept _ (by simp [ctrLoopPublicRegisters]) (by decide) (by decide) (by decide) (by decide)
  · rw [countS, countT, count, chunk]
  · exact kept _ (by simp [ctrLoopPublicRegisters]) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem ctr_cipher_public (base : BitVec 64) {s t : CPU} (same : PublicFlow stagePublicRegisters s t)
    (pc : s.pc = ctrXorPC base 0x170) (aligned : base.toNat % 2 = 0)
    (a : Encrypt4Access (ctrEncryptEntry s)) (b : Encrypt4Access (ctrEncryptEntry t)) :
    observations (ctrEncryptArgs ++ [ctrEncryptCall]) s = observations (ctrEncryptArgs ++ [ctrEncryptCall]) t ∧
      encryptEvents (ctrEncryptEntry s) = encryptEvents (ctrEncryptEntry t) ∧
      PublicFlow ctrLoopPublicRegisters (ctrEncryptBatch s) (ctrEncryptBatch t) ∧
      (ctrEncryptBatch s).pc = ctrXorPC base 0x178 := by
  have pcT := same.pc.symm.trans pc
  have arguments := public_fragment (ops := ctrEncryptArgs ++ [ctrEncryptCall]) (selected := []) (by decide +kernel) same
  have argsS := ctr_encrypt_entry_effect base s pc
  have argsT := ctr_encrypt_entry_effect base t pcT
  have reg (u : CPU) (pos : u.pc = ctrXorPC base 0x170) (r : Reg) :
      (ctrEncryptEntry u).reg r = (((u.put 10#5 (u.reg 9#5)).put 11#5 (u.reg 2#5)).put 1#5 (ctrXorPC base 0x178)).reg r := by
    rw [ctr_encrypt_entry_effect base u pos]
    rfl
  have called : PublicFlow encryptPublicRegisters (ctrEncryptEntry s) (ctrEncryptEntry t) := by
    refine ⟨(congrArg CPU.pc argsS).trans (congrArg CPU.pc argsT).symm, ?_⟩
    intro r member
    simp only [encryptPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simpa (config := {decide := true}) only [reg s pc, reg t pcT, Crypto.RISCV64.reg_put, if_false] using
        same.regs 2#5 (by simp [stagePublicRegisters])
    · simpa (config := {decide := true}) only [reg s pc, reg t pcT, Crypto.RISCV64.reg_put, if_true, if_false] using
        same.regs 9#5 (by simp [stagePublicRegisters])
    · simpa (config := {decide := true}) only [reg s pc, reg t pcT, Crypto.RISCV64.reg_put, if_true, if_false] using
        same.regs 2#5 (by simp [stagePublicRegisters])
  have trace := encrypt4_public_trace base called (congrArg CPU.pc argsS) aligned a b
  have left := ctr_encrypt_batch_effect base s pc aligned a
  have right := ctr_encrypt_batch_effect base t pcT aligned b
  have saved (i : Fin 13) (keep : 2 ≤ i.val) (member : (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register ∈ stagePublicRegisters) :
      (ctrEncryptBatch s).reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
        (ctrEncryptBatch t).reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    rw [left.saved i keep, right.saved i keep]
    exact same.regs _ member
  refine ⟨arguments.1, trace, ⟨left.pc.trans right.pc.symm, ?_⟩, left.pc⟩
  intro r member
  simp only [ctrLoopPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · rw [left.stack, right.stack]; exact same.regs 2#5 (by simp [stagePublicRegisters])
  · exact saved 2 (by decide) (by decide)
  · exact saved 3 (by decide) (by decide)
  · exact saved 4 (by decide) (by decide)
  · exact saved 5 (by decide) (by decide)
  · exact saved 6 (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem ctr_iteration_public_trace (base : BitVec 64) {s t : CPU} (same : PublicFlow ctrLoopPublicRegisters s t)
    (pc : s.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0)
    (a : CtrIterationAccess s) (b : CtrIterationAccess t) :
    iterationEvents s = iterationEvents t ∧ PublicFlow ctrLoopPublicRegisters (runCtrIteration s) (runCtrIteration t) := by
  have first := batch_public same
  have stage := ctr_stage_public_trace 4 first.2
  obtain ⟨zero, _, start, _⟩ := ctr_batch_start_effect base s pc a.active
  have position : (ctrStaged s).pc = ctrXorPC base 0x170 := by
    have result := ctr_stage_batch_effect base (ctrBatchStart s) 4 (by decide) zero start
    rw [ctrStaged, result.pc, if_pos rfl]
  obtain ⟨call, cipher, agreement, cursor⟩ := ctr_cipher_public base stage.2 position aligned a.encrypt b.encrypt
  have setup := copy_setup_public base agreement cursor
  have copy := copy_chunk_public_trace setup.2
  have final : PublicFlow copyPublicRegisters (runCtrIteration s) (runCtrIteration t) := copy.2
  refine ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append first.1 stage.1) call) cipher) setup.1) copy.1, final.pc, ?_⟩
  intro r member
  simp only [ctrLoopPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact final.regs _ (by decide)

end Crypto.AES128CTR.RISCV64
