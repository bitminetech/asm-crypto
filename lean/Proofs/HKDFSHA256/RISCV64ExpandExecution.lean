import Proofs.HKDFSHA256.RISCV64ExpandOutput

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution runOpsEvents keyStepBound restoredFrame returnCode
  FinishTrace return_events epilogueEvents returned_other_register)

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

def expandBlockBound (info : Nat) : Nat :=
  220 + callSteps (65 + info) + callSteps (97 + info) + callSteps 96

def expandStepBound (prk info : Nat) : Nat :=
  80 + keyStepBound prk + 8 * (info / 8) + 7 * (info % 8) + 255 * expandBlockBound info

structure BlockTrace (base : Addr) (b : ExpandBuffers) (s head : CPU) (prk info : ByteList)
    (length iteration : Nat) (events : List (List Access)) where
  message : CPU
  digest : CPU
  bodyEvents : List (List Access)
  hmacEvents : List (List Access)
  copyEvents : List (List Access)
  inputTrace : InnerObservations base b s head info iteration bodyEvents
  formatted : MessageReady base b s head message prk info iteration
  hmacTrace : FinishTrace base (finishCallState base message)
    (hkdfBlockInner prk info iteration b.scratch.bytes) (hmacKey prk) hmacEvents
  finished : DigestReady base b s head digest prk info length iteration
  outputTrace : OutputTrace base b s digest length iteration copyEvents
  shape : events = (bodyEvents ++ (runOpsEvents finishCallCode message ++ hmacEvents)) ++ copyEvents

theorem ExpandCall.expand_block {base s b prk info length iteration head events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events head) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProgramExecution base head obs out ∧ obs.length ≤ expandBlockBound info.bytes.size ∧
      LoopInvariant base b s out prk info length (iteration + 1) ∧
      Nonempty (BlockTrace base b s head prk info length iteration obs) := by
  obtain ⟨message, msgObs, msgRun, n, formatted, inner⟩ := c.write_inner room prior inv more
  let through := prior.append msgRun
  obtain ⟨ready, body, hmac, digestRun, m, digest, bodyShape, traced⟩ := c.finish_block room through inv formatted
  obtain ⟨out, copy, copyRun, k, next, ⟨observed⟩⟩ := c.copy_output room (through.append digestRun) inv digest more
  refine ⟨out, _, (msgRun.append digestRun).append copyRun, ?_, next,
    ⟨⟨message, ready, msgObs, hmac, copy, inner, formatted, traced, digest, observed, ?_⟩⟩⟩
  · simp only [List.length_append, expandBlockBound]
    have bound : (hkdfBlockInner prk info iteration b.scratch.bytes).bytes.size =
        if iteration = 0 then 65 + info.bytes.size else 97 + info.bytes.size := by
      rw [hkdfBlockInner_size]
      split <;> omega
    rw [bound] at m
    split at m <;> omega
  · rw [bodyShape]

theorem ExpandCall.leave_loop {base s b prk info length head events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events head)
    (inv : LoopInvariant base b s head prk info length (hkdfBlockCount length))
    (success : expandStatus b prk info length = 0) :
    ∃ out obs, ProgramExecution base head obs out ∧ obs.length = 17 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      obs = (runOpsEvents loopCode head ++ runOpsEvents successCode (loopState head)) ++
        epilogueEvents .hkdfExpand (routineAddress base expand + 0x1cc#64) (localStack s) := by
  let checked := loopState head
  let ready := successState checked
  have atZero : checked.pc = routineAddress base expand + 0x1ca#64 := by
    simpa only [lt_irrefl, if_false] using inv.guard_path room (Nat.le_refl _)
  have branch := loop_fetched base head inv.pc (c.code.preserved prior)
  have through := prior.append branch
  have result := success_fetched base checked atZero (c.code.preserved through)
  have atReturn : ready.pc = routineAddress base expand + 0x1cc#64 := by
    change checked.pc + 2#64 = _
    rw [atZero, BitVec.add_assoc]
    rfl
  have stack : ready.reg 2#5 = localStack s := by
    simpa (config := {decide := true}) only [ready, successState, checked, loopState, reg_advance, reg_put, if_false] using inv.sp
  obtain ⟨back, sp, pc, mem, value, saved⟩ :=
    c.return_from (through.append result) atReturn stack (fun p h => inv.spills p h)
  refine ⟨_, _, (branch.append result).append back, rfl, ⟨?_, sp, pc, saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [value, success]
    simp (config := {decide := true}) only [ready, successState, reg_advance, reg_put, if_false, if_true]
  · intro failed
    exact (failed success).elim
  · intro _
    rw [mem]
    exact inv.finished_output rfl
  · intro _
    rw [mem]
    exact inv.innerSize
  · intro _ i
    rw [mem]
    exact inv.infoAt i
  · intro _ prev index
    rw [mem]
    exact inv.scratchInner prev index
  · intro p _ stackOff scratchOff outputOff
    rw [mem]
    exact inv.frame p stackOff scratchOff outputOff
  · intro r hr
    have keep : ready.reg r = head.reg r := by
      rcases hr with rfl | rfl <;>
        simp (config := {decide := true}) only [ready, successState, checked, loopState, reg_advance,
          reg_put, if_false, if_true]
    have ret : (restoredFrame .hkdfExpand ready).reg r = ready.reg r := by
      rcases hr with rfl | rfl <;>
        exact returned_other_register .hkdfExpand ready _ (by decide) (by decide +kernel)
    exact ret.trans (keep.trans (inv.platform r hr))
  · intro zero _ p _ noStack noHeader noInfo noOutput
    rw [mem]
    exact inv.zeroFrame zero p noStack noHeader noInfo noOutput
  · rw [return_events, atReturn, stack]

theorem expandReturnLast (base sp : Addr) :
    (epilogueEvents .hkdfExpand (routineAddress base expand + 0x1cc#64) sp).getLast? =
      some [.fetch (routineAddress base expand + 0x1e8#64) 2] := by
  simp only [epilogueEvents, List.getLast?_append, List.getLast?_cons_cons,
    List.getLast?_singleton, Option.some_or, BitVec.add_assoc]
  rfl

theorem ExpandCall.execution_with_return {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ∃ out events, ProgramExecution base s events out ∧ events.length ≤ expandStepBound prk.bytes.size info.bytes.size ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      events.getLast? = some [.fetch (routineAddress base expand + 0x1e8#64) 2] := by
  by_cases success : expandStatus b prk info length = 0
  · let limit := hkdfBlockCount length
    let perBlock := expandBlockBound info.bytes.size
    let valid : Nat → CPU → Prop := fun i t =>
      LoopInvariant base b s t prk info length i ∧ ∃ obs, ProgramExecution base s obs t
    have room := expand_room_of_status success
    obtain ⟨checked, first, checkRun, checkCount, preflight⟩ := c.preflight
    obtain ⟨keyed, keyObs, keySub, keyRun, keyCount, _, _, keyResult⟩ := c.normalize_key checkRun preflight success
    let throughKey := checkRun.append keyRun
    obtain ⟨copied, infoObs, infoRun, _, infoCount, infoResult⟩ := c.copy_info room.scratch throughKey keyResult
    let throughInfo := throughKey.append infoRun
    obtain ⟨start, seedObs, seedRun, seedCount, inv, _⟩ := c.seed_loop room throughInfo infoResult
    let throughSeed := throughInfo.append seedRun
    have step (i : Nat) (more : i < limit) (head : CPU) (reach : valid i head) :
        ∃ out obs, ProgramExecution base head obs out ∧ valid (i + 1) out ∧ obs.length ≤ perBlock := by
      obtain ⟨prev, observed, ran⟩ := reach
      obtain ⟨out, obs, execution, bound, next, _⟩ := c.expand_block room ran prev more
      exact ⟨out, obs, execution, ⟨next, _, ran.append execution⟩, bound⟩
    obtain ⟨head, loopObs, loopRun, loopReady, loopCount⟩ :=
      repeat_verified (ProgramExecution base) (ProgramExecution.nil (base := base))
        (fun a b => a.append b) valid limit perBlock step 0 limit (Nat.zero_add _) start ⟨inv, _, throughSeed⟩
    obtain ⟨out, endObs, back, endCount, result, last⟩ := c.leave_loop room (throughSeed.append loopRun) loopReady.1 success
    have bound : limit ≤ 255 := hkdfBlockCount_bound length room.lengthBound
    have loopTotal := loopCount.trans (Nat.mul_le_mul_right perBlock bound)
    refine ⟨out, _, (throughSeed.append loopRun).append back, ?_, result, ?_⟩
    · change (((first ++ keyObs) ++ infoObs ++ seedObs) ++ loopObs ++ endObs).length ≤ _
      simp only [List.length_append, expandStepBound]
      omega
    · simp only [last, List.getLast?_append, expandReturnLast, Option.some_or]
  · obtain ⟨out, obs, run, count, result, last⟩ := c.failure_with_events success
    refine ⟨out, obs, run, ?_, result, ?_⟩
    · unfold expandStepBound
      omega
    · simp only [last, List.getLast?_append, expandReturnLast, Option.some_or]

theorem ExpandCall.execution {base s b prk info length} (c : ExpandCall base s b prk info length) :
    ∃ out events, ProgramExecution base s events out ∧ events.length ≤ expandStepBound prk.bytes.size info.bytes.size ∧
      ExpandResult b s out prk info length (fun _ => True) := by
  obtain ⟨out, events, ran, budget, result, _⟩ := c.execution_with_return
  exact ⟨out, events, ran, budget, result⟩

end Crypto.HKDFSHA256.RISCV64
