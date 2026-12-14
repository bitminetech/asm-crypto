import Proofs.HKDFSHA256.ARM64ExpandBlock
import Proofs.HKDFSHA256.ARM64ExpandSeed

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress decodeRange runRange rangeEvents
  restoreCode restoreState keyStepBound finishStepBound shaStepBound frameReturnEvents GrantsPreserved localBodies)

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

def expandStepBound (prkLength infoLength : Nat) : Nat :=
  60 + keyStepBound prkLength + 6 * (infoLength / 8) + 5 * (infoLength % 8) +
    255 * (116 + finishStepBound (97 + infoLength))

private theorem finish_bound (length cap : Nat) (h : length ≤ cap) :
    finishStepBound length ≤ finishStepBound cap := by
  unfold finishStepBound shaStepBound
  omega

theorem ExpandLocalMemory.leave_loop {base s b prk info length head code}
    (c : ExpandLocalMemory base s b prk info length code) (room : ExpandRoom b info length)
    (grants : GrantsPreserved s.mem head.mem)
    (loaded : (expandProgram base).CodeLoaded head.mem)
    (inv : LoopInvariant base b s head prk info length (hkdfBlockCount length))
    (success : expandStatus b prk info length = 0) :
    ∃ out obs, ProfileExpandLocal base head obs out ∧ obs.length ≤ 10 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      obs = (rangeEvents expand 0xe8 2 head ++ rangeEvents expand 0x1e0 1 (loopGuard head)) ++
        frameReturnEvents (routineAddress base expand + 0x1e4#64) (localStack s) 192#64 (s.readReg64 .lr) := by
  let checked := loopGuard head
  let ready := (checked.writeReg64 .x0 0#64).setPC (checked.pc + 4#64)
  have position : checked.pc = routineAddress base expand + 0x1e0#64 := by
    simpa only [lt_irrefl, if_false] using inv.guard_path room (Nat.le_refl _)
  have branch := profile_expand_range inv.pc (by decide) loaded
    (by decide +kernel) (expand_loop_guard head) inv.live
  have mov : runRange expand 0x1e0 1 checked = some ready := by
    have decode : decodeRange expand 0x1e0 1 = some [.moveWide .W64 .MOVZ .x0 0#16 0] :=
      by decide +kernel
    rw [runRange, decode]
    rfl
  have setResult := profile_expand_range position (by decide) (branch.1.keeps_code loaded) (by decide +kernel) mov inv.live
  have readyPC : ready.pc = routineAddress base expand + 0x1e4#64 := by
    change checked.pc + 4#64 = _
    rw [position, BitVec.add_assoc]
    rfl
  obtain ⟨back, sp, pc, live, memory, status, regs, exitShape⟩ :=
    c.return_from (grants.trans (branch.1.append setResult.1).entry_grants)
      ((branch.1.append setResult.1).keeps_code loaded) readyPC inv.live inv.sp inv.spills
  refine ⟨restoreState ready 192#64, _, (branch.1.append setResult.1).append back, ?_,
    ⟨?_, sp, pc, live, regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have count : (rangeEvents expand 0x1e4 7 ready).length = 7 := by
      simp [rangeEvents, expand_restore_decoded, restoreCode]
    rw [List.length_append, List.length_append, branch.2, setResult.2, count]
  · rw [status]
    change (ready.readReg64 .x0) = BitVec.ofNat 64 (expandStatus b prk info length)
    rw [success]
    rfl
  · intro fail
    exact (fail success).elim
  · intro _
    rw [memory]
    exact inv.finished_output rfl
  · intro p _ outsideStack outsideScratch outsideOutput
    rw [memory]
    exact inv.frame p outsideStack outsideScratch outsideOutput
  · intro _
    rw [memory]
    exact inv.innerSize
  · intro _ i
    rw [memory]
    exact inv.infoAt i
  · intro _ prev index
    rw [memory]
    exact inv.scratchInner prev index
  · intro zero _ p _ noStack noHeader noInfo noOutput
    rw [memory]
    exact inv.zeroFrame (show hkdfBlockCount length = 0 by rw [zero]; decide) p noStack noHeader noInfo noOutput
  · rw [exitShape, readyPC, show ready.sp = localStack s from inv.sp]

theorem leave_loop {base s b prk info length head events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events head)
    (inv : LoopInvariant base b s head prk info length (hkdfBlockCount length))
    (success : expandStatus b prk info length = 0) :
    ∃ out obs, LinkedExecution base head obs out ∧ obs.length ≤ 10 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      obs = (rangeEvents expand 0xe8 2 head ++ rangeEvents expand 0x1e0 1 (loopGuard head)) ++
        frameReturnEvents (routineAddress base expand + 0x1e4#64) (localStack s) 192#64 (s.readReg64 .lr) := by
  obtain ⟨out, obs, ran, fields⟩ :=
    c.localMemory.leave_loop room prior.grants (prior.keeps_code _ c.executable) inv success
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), fields⟩

theorem ExpandCall.execution {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ∃ out events, LinkedExecution base s events out ∧ events.length ≤ expandStepBound prk.bytes.size info.bytes.size ∧
      ExpandResult b s out prk info length (fun _ => True) := by
  by_cases success : expandStatus b prk info length = 0
  · let limit := hkdfBlockCount length
    let blockBound := 116 + finishStepBound (97 + info.bytes.size)
    let valid : Nat → Arm64.State → Prop := fun i t =>
      LoopInvariant base b s t prk info length i ∧ ∃ obs, LinkedExecution base s obs t
    have room := expand_room_of_success success
    obtain ⟨checked, checkedObs, checkRun, checkCount, preflight, _⟩ := c.preflight
    obtain ⟨keyed, keyObs, keyRun, keyCount, keyResult, _⟩ := c.normalize_key checkRun preflight success
    let throughKey := checkRun.append keyRun
    obtain ⟨copied, copyObs, copyRun, copyCount, copyResult, _⟩ := c.copy_info room throughKey keyResult
    let throughInfo := throughKey.append copyRun
    obtain ⟨body, seedObs, seedRun, seedCount, initial, _⟩ := c.seed_loop room throughInfo copyResult
    let throughSeed := throughInfo.append seedRun
    have one (i : Nat) (more : i < limit) (head : Arm64.State) (reach : valid i head) :
        ∃ out obs, LinkedExecution base head obs out ∧ valid (i + 1) out ∧ obs.length ≤ blockBound := by
      obtain ⟨inv, prior, reached⟩ := reach
      obtain ⟨out, obs, step, count, next, _⟩ := c.expand_block room reached inv more
      have bytes : (hkdfBlockInner prk info i b.scratch.bytes).bytes.size ≤ 97 + info.bytes.size := by
        rw [hkdfBlockInner_size]
        split <;> omega
      exact ⟨out, obs, step, ⟨next, _, reached.append step⟩, count.trans (Nat.add_le_add_left (finish_bound _ _ bytes) _)⟩
    obtain ⟨head, blockObs, loop, invariants, blockCount⟩ :=
      repeat_verified (LinkedExecution base) (LinkedExecution.nil (base := base))
        (fun a b => a.append b) valid limit blockBound one 0 limit (Nat.zero_add _) body
        ⟨initial, _, throughSeed⟩
    obtain ⟨out, finishObs, tail, tailCount, result, _⟩ :=
      leave_loop c room (throughSeed.append loop) invariants.1 success
    refine ⟨out, _, ((throughSeed.append loop).append tail), ?_, result⟩
    have maxBlocks : limit ≤ 255 := hkdfBlockCount_bound length room.lengthBound
    have loopBound := blockCount.trans (Nat.mul_le_mul_right blockBound maxBlocks)
    change ((((checkedObs ++ keyObs) ++ copyObs) ++ seedObs) ++ blockObs ++ finishObs).length ≤ _
    simp only [List.length_append, expandStepBound]
    dsimp only [blockBound] at loopBound
    omega
  · obtain ⟨out, events, run, count, result, _⟩ := c.failure_execution success
    refine ⟨out, events, run, count.trans ?_, result⟩
    unfold expandStepBound
    omega

end Crypto.HKDFSHA256.ARM64
