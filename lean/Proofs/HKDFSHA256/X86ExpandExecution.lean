import Proofs.HKDFSHA256.X86ExpandReturn
import Proofs.HKDFSHA256.X86ExpandOutput
import Proofs.HMACSHA256.X86Bounds
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution rangeEvents
  finishNativeEvents finish_native_step_bound finishStepBound keyNativeEvents key_native_step_bound keyStepBound
  frameReturnEvents frame_return_events returnCode PadSite copyEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def expandBlockBound (info : Nat) : Nat := 144 + finishStepBound (65 + info) + finishStepBound (97 + info)
def expandStepBound (prk info : Nat) : Nat := 80 + info + keyStepBound prk + 255 * expandBlockBound info

theorem rangeEvents_count (code : List Instr) (s : Cpu) : (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [rangeEvents, List.length_cons, ih]

structure BlockTrace (base : Val) (b : ExpandBuffers) (s head : Cpu) (prk info : ByteList) (length i : Nat)
    (events : List Event) where
  message : Cpu
  digest : Cpu
  inputObs : List Event
  finishObs : List Event
  outputObs : List Event
  inputTrace : InnerTrace base b s head info i inputObs
  formatted : MessageReady base b s head message prk info i
  finished : DigestReady base b s head digest prk info length i
  outputTrace : OutputTrace base b s digest length i outputObs
  finishShape : finishObs = rangeEvents finishCallCode message ++ finishNativeEvents base
    (expandFinishState base message) (hkdfBlockInner prk info i b.scratch.bytes) (hmacKey prk)
  shape : events = (inputObs ++ finishObs) ++ outputObs

private theorem pad_count (pc src dst : Val) : (PadSite.hkdf.events pc src dst 8).length = 24 := rfl

theorem ExpandCall.expand_block {base au s b prk info length i head events}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events head) (inv : LoopInvariant base b s head prk info length i)
    (more : i < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base au head obs out ∧ obs.length ≤ expandBlockBound info.bytes.size ∧
      LoopInvariant base b s out prk info length (i + 1) ∧
      Nonempty (BlockTrace base b s head prk info length i obs) := by
  obtain ⟨message, input, inputRun, formatted, inputTrace⟩ := c.write_inner room prior inv more
  let through := prior.append inputRun
  obtain ⟨digest, finish, finishRun, finished, finishShape⟩ := c.finish_block room through inv formatted
  obtain ⟨out, output, outputRun, outputCount, next, ⟨outputTrace⟩⟩ :=
    c.copy_output room (through.append finishRun) inv finished more
  refine ⟨out, _, (inputRun.append finishRun).append outputRun, ?_, next,
    ⟨⟨message, digest, input, finish, output, inputTrace, formatted, finished, outputTrace, finishShape, rfl⟩⟩⟩
  have inputBound : input.length ≤ 90 := by
    rw [inputTrace.shape]
    simp only [List.length_append, List.length_cons, List.length_nil, rangeEvents_count, pad_count]
    by_cases first : i = 0
    · rw [if_pos first, rangeEvents_count]
      change 2 + 4 + 3 + 2 + 1 + 24 ≤ 90
      decide
    · rw [if_neg first, rangeEvents_count]
      change 2 + 4 + 3 + 9 + 1 + 24 ≤ 90
      decide
  have bound := finish_native_step_bound base (expandFinishState base message)
    (hkdfBlockInner prk info i b.scratch.bytes) (hmacKey prk)
  have inner : (hkdfBlockInner prk info i b.scratch.bytes).bytes.size =
      if i = 0 then 65 + info.bytes.size else 97 + info.bytes.size := by
    rw [hkdfBlockInner_size]
    split <;> omega
  simp only [List.length_append, finishShape, rangeEvents_count, expandBlockBound]
  change _ + (4 + _) + _ ≤ _
  rw [inner] at bound
  split at bound <;> omega

theorem LoopInvariant.finished_output {base b s head prk info length i}
    (inv : LoopInvariant base b s head prk info length i) (complete : i = hkdfBlockCount length) :
    EncodedByteList (byteView head.mem) b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩ := by
  apply encoded_hkdf_output _ _ _ _ _ _
    ((byteView_read64 _ _).symm.trans inv.outputSize) ((byteView_read64 _ _).symm.trans inv.outputOffset)
    ((byteView_read64 _ _).symm.trans inv.outputCount)
  intro j
  have completePrefix := (congrArg (hkdfPrefix prk.bytes info.bytes length) complete).trans
    (hkdfPrefix_complete prk.bytes info.bytes length)
  have index : j.val < (hkdfPrefix prk.bytes info.bytes length i).size := by
    rw [completePrefix, hkdfExpandBytes_size]
    exact j.isLt
  exact (inv.outputAt ⟨j.val, index⟩).trans (congrArg (fun bytes : ByteArray => bytes[j.val]!.toBitVec) completePrefix)

theorem ExpandCall.keeps_link {base au s b prk info length head obs}
    (c : ExpandCall base au s b prk info length) (run : LinkedExecution base au s obs head) :
    head.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply X86.Mem.readN_congr
  intro i hi
  apply run.keeps_readonly
  apply c.noWriteReturn
  apply caller_region_contains_offset (returnSlot s)
  · rw [c.return_slice]
    exact c.slice_valid 856 8 (by decide)
  · exact hi

theorem ExpandLocalCall.leave_loop {base au s b prk info length head events pre}
    (c : ExpandLocalCall base au s b prk info length extra textRegion) (room : ExpandRoom b info length)
    (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (prior : LinkedExecution base au pre events head)
    (inv : LoopInvariant base b s head prk info length (hkdfBlockCount length))
    (link : ∀ p, (returnSlot s).Contains p → head.mem.read p = s.mem.read p)
    (success : expandStatus b prk info length = 0) :
    ∃ out obs, LinkedExecution base au head obs out ∧ obs.length = 11 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      obs = (rangeEvents loopCode head ++ rangeEvents successCode (loopState head)) ++
        frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64) (localStack s) := by
  let checked := loopState head
  let ready := successState checked
  have atSuccess : checked.rip = routineAddress base expand + 0x1cb#64 := by
    simpa only [lt_irrefl, if_false] using inv.guard_path room (Nat.le_refl _)
  have branch := loop_fetched head inv.pc inv.live inv.df
    (prior.keeps_routine expand loadedAt (fun j hj => (c.text j hj).2.2)) c.text
    (inv.sp.symm ▸ c.progress_read)
  have through := prior.append branch
  have direction : checked.flags.df = false := by
    simpa only [checked, loopState, Flags.sub, Flags.fromResult] using inv.df
  have status := success_fetched checked atSuccess inv.live direction
    (through.keeps_routine expand loadedAt (fun j hj => (c.text j hj).2.2)) c.text
  have atReturn : ready.rip = routineAddress base expand + 0x1d0#64 := by
    change checked.rip + 5#64 = _
    rw [atSuccess, BitVec.add_assoc]
    rfl
  have stack : ready.regs.get .rsp = localStack s := by
    simp (config := {decide := true}) only [ready, successState, checked, loopState, Regs.get_set_ne, inv.sp]
  have finished := through.append status
  obtain ⟨back, sp, pc, live, df, memory, value, saved⟩ :=
    c.return_from loadedAt finished atReturn stack inv.live direction (fun p h => inv.spills p h) (by
      apply Mem.readN_congr
      intro k hk
      change k < 8 at hk
      have hit := caller_region_contains_offset (returnSlot s) (c.return_slice.symm ▸ c.slice_valid (extra + 160) 8 (by first | decide | omega)) k hk
      exact ((branch.append status).keeps_readonly _ (c.noWriteReturn _ hit)).trans (link _ hit))
  refine ⟨_, _, (branch.append status).append back, ?_,
    ⟨?_, sp, pc, live, df, saved, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.length_append, rangeEvents_count]
    decide
  · rw [value, success]
    change (checked.regs.set .rax 0#64).get .rax = 0#64
    exact Regs.get_set_same _ _ _
  · intro failure
    exact (failure success).elim
  · intro _
    rw [memory]
    exact inv.finished_output rfl
  · intro p _ offStack offScratch offOutput
    rw [memory]
    exact inv.frame p offStack offScratch offOutput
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
  · have trace := frame_return_events .hkdfExpand ready inv.live
    change rangeEvents (returnCode 104#64 4) (successState checked) =
      frameReturnEvents .hkdfExpand ready.rip (ready.regs.get .rsp) at trace
    rw [trace, atReturn, stack]

theorem ExpandCall.leave_loop {base au s b prk info length head events}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events head)
    (inv : LoopInvariant base b s head prk info length (hkdfBlockCount length))
    (success : expandStatus b prk info length = 0) :
    ∃ out obs, LinkedExecution base au head obs out ∧ obs.length = 11 ∧
      ExpandResult b s out prk info length (fun _ => True) ∧
      obs = (rangeEvents loopCode head ++ rangeEvents successCode (loopState head)) ++
        frameReturnEvents .hkdfExpand (routineAddress base expand + 0x1d0#64) (localStack s) :=
  c.toExpandLocalCall.leave_loop room c.loaded prior inv (fun p on => prior.keeps_readonly p (c.noWriteReturn p on)) success

theorem ExpandCall.execution {base au s b prk info length} (c : ExpandCall base au s b prk info length) :
    ∃ out events, LinkedExecution base au s events out ∧ events.length ≤ expandStepBound prk.bytes.size info.bytes.size ∧
      ExpandResult b s out prk info length (fun _ => True) := by
  by_cases success : expandStatus b prk info length = 0
  · let limit := hkdfBlockCount length
    let perBlock := expandBlockBound info.bytes.size
    let valid : Nat → Cpu → Prop := fun i t =>
      LoopInvariant base b s t prk info length i ∧ ∃ obs, LinkedExecution base au s obs t
    have room := expand_room_of_status success
    obtain ⟨checked, first, checkRun, checkCount, preflight⟩ := c.preflight
    obtain ⟨keyed, keyObs, keyRun, keyShape, keyResult⟩ := c.normalize_key checkRun preflight success
    let throughKey := checkRun.append keyRun
    obtain ⟨copied, infoObs, infoRun, infoShape, infoResult⟩ := c.copy_info room.scratch throughKey keyResult
    let throughInfo := throughKey.append infoRun
    obtain ⟨start, seedObs, seedRun, inv, seedShape⟩ := c.seed_loop room throughInfo infoResult
    let throughSeed := throughInfo.append seedRun
    have step (i : Nat) (more : i < limit) (head : Cpu) (reach : valid i head) :
        ∃ out obs, LinkedExecution base au head obs out ∧ valid (i + 1) out ∧ obs.length ≤ perBlock := by
      obtain ⟨prev, _, ran⟩ := reach
      obtain ⟨out, obs, execution, bound, next, _⟩ := c.expand_block room ran prev more
      exact ⟨out, obs, execution, ⟨next, _, ran.append execution⟩, bound⟩
    obtain ⟨head, loopObs, loopRun, loopReady, loopCount⟩ :=
      repeat_verified (LinkedExecution base au) (LinkedExecution.nil (base := base) (authority := au))
        (fun a b => a.append b) valid limit perBlock step 0 limit (Nat.zero_add _) start ⟨inv, _, throughSeed⟩
    obtain ⟨out, endObs, back, endCount, result, _⟩ := c.leave_loop room (throughSeed.append loopRun) loopReady.1 success
    have bound : limit ≤ 255 := hkdfBlockCount_bound length room.lengthBound
    have loopTotal := loopCount.trans (Nat.mul_le_mul_right perBlock bound)
    have keyBound := key_native_step_bound base (expandKeyState base checked) prk
    refine ⟨out, _, (throughSeed.append loopRun).append back, ?_, result⟩
    change (((first ++ keyObs) ++ infoObs ++ seedObs) ++ loopObs ++ endObs).length ≤ _
    simp only [expandStepBound, keyShape, infoShape, seedShape, List.length_append, rangeEvents_count, endCount,
      copyEvents, List.length_map, List.length_range]
    change first.length + (2 + _) + (4 + _) + (5 + 2) + loopObs.length + 11 ≤ _
    exact (by first | decide | omega)
  · obtain ⟨out, obs, ran, bound, result⟩ := c.failure_execution success
    exact ⟨out, obs, ran, bound.trans (by unfold expandStepBound; omega), result⟩

end Crypto.HKDFSHA256.X86_64
