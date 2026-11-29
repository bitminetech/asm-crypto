import Proofs.HKDFSHA256.X86ExpandOutputCode

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution RangeReady rangeStates rangeAddresses rangeEvents
  range_ready_of_events linked_ready_range_executes localBodies localAccesses ReadWord WriteWord word_rights
  move_reg staticEvents)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5900000

private theorem outputCode_at (s : Cpu) (live : s.ms = none) :
    (rangeStates outputSetupCode s).map Cpu.rip = rangeAddresses s.rip outputSetupCode ∧
    (∀ t ∈ rangeStates outputSetupCode s, t.ms = none ∧ t.flags.df = s.flags.df) ∧
    rangeEvents outputSetupCode s =
      staticEvents s.rip outputSetupCode
        [[], [⟨false, s.regs.get .rsp + 96#64, 8⟩], [], [], [], [], [], [⟨false, s.regs.get .rsp + 96#64, 8⟩]] := by
  have first : outputSetupCode[0] = ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ := rfl
  have src : outputSetupCode[5] = ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩ := rfl
  have dst : outputSetupCode[6] = ⟨.lea .q .rdi {base := some .r13, disp := 24#64}, 4⟩ := rfl
  let code := [outputSetupCode[0], outputSetupCode[1], outputSetupCode[2], outputSetupCode[3],
    outputSetupCode[4], outputSetupCode[5], outputSetupCode[6], outputSetupCode[7]]
  change (rangeStates code s).map Cpu.rip = rangeAddresses s.rip code ∧
    (∀ t ∈ rangeStates code s, t.ms = none ∧ t.flags.df = s.flags.df) ∧
    rangeEvents code s = staticEvents s.rip code
      [[], [⟨false, s.regs.get .rsp + 96#64, 8⟩], [], [], [], [], [], [⟨false, s.regs.get .rsp + 96#64, 8⟩]]
  simp (config := {decide := true}) only [code, rangeStates, rangeAddresses, rangeEvents, staticEvents, first, src, dst,
    move_reg, sub_progress, move_maximum, compare_maximum, select_maximum, lea_reg, live,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
    or_false, Flags.sub, Flags.fromResult, BitVec.add_assoc]
  split <;>
    simp (config := {decide := true}) [outputSetupCode, rangeStates, rangeAddresses, rangeEvents, localAccesses,
      dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same, Size.bytes,
      show (0 : Val) = 0#64 from rfl, BitVec.add_assoc, live]

theorem output_events {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents outputSetupCode s = rangeEvents outputSetupCode t := by
  rw [(outputCode_at s liveS).2.2, (outputCode_at t liveT).2.2, pc, sp]

theorem output_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x199#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (read : ReadWord au (s.regs.get .rsp + 96#64)) :
    LinkedExecution base au s (rangeEvents outputSetupCode s) (outputArgs s) := by
  obtain ⟨pcs, states, events⟩ := outputCode_at s live
  have granted : RangeReady expand base au 0x199 s outputSetupCode := by
    refine range_ready_of_events output_setup_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_
      (fun t ht => ⟨(states t ht).1, (states t ht).2.trans df⟩) ?_
    · unfold outputSetupCode
      hmac_x86_known
    · simpa only [pc] using pcs
    · rw [events]
      intro e observed operand seen p hit
      have h := And.intro observed seen
      simp only [staticEvents, outputSetupCode, rangeAddresses, List.zip_cons_cons, List.zip_nil_left,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ⟨atPC | atPC | atPC | atPC | atPC | atPC | atPC | atPC, seen⟩ <;> rw [atPC] at seen
      all_goals try exact False.elim (List.not_mem_nil seen)
      all_goals obtain rfl := List.mem_singleton.mp seen
      all_goals exact word_rights au false _ read p hit
  exact linked_ready_range_executes expand base au 0x199 s outputSetupCode (by simp [localBodies])
    image (fun j hj => (text j hj).2.2) granted

private theorem counterCode_at (s : Cpu) (live : s.ms = none) :
    (rangeStates stepLoopCode s).map Cpu.rip = rangeAddresses s.rip stepLoopCode ∧
    (∀ t ∈ rangeStates stepLoopCode s, t.ms = none ∧ t.flags.df = s.flags.df) ∧
    rangeEvents stepLoopCode s = staticEvents s.rip stepLoopCode
      [[⟨false, s.regs.get .rsp + 96#64, 8⟩, ⟨true, s.regs.get .rsp + 96#64, 8⟩], [], []] := by
  let code := [stepLoopCode[0], stepLoopCode[1], stepLoopCode[2]]
  change (rangeStates code s).map Cpu.rip = rangeAddresses s.rip code ∧
    (∀ t ∈ rangeStates code s, t.ms = none ∧ t.flags.df = s.flags.df) ∧
    rangeEvents code s = staticEvents s.rip code
      [[⟨false, s.regs.get .rsp + 96#64, 8⟩, ⟨true, s.regs.get .rsp + 96#64, 8⟩], [], []]
  simp (config := {decide := true}) only [code, rangeStates, rangeAddresses, rangeEvents,
    step_progress, step_count, live, Flags.inc, Flags.add, Flags.fromResult, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]
  simp [staticEvents, stepLoopCode, rangeAddresses, localAccesses, dataAccesses, operandAccess,
    Ea.addr, Ea.offset, Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_assoc, live]

theorem loop_step_events {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents stepLoopCode s = rangeEvents stepLoopCode t := by
  rw [(counterCode_at s liveS).2.2, (counterCode_at t liveT).2.2, pc, sp]

theorem step_loop_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x1bd#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (read : ReadWord au (s.regs.get .rsp + 96#64)) (write : WriteWord au (s.regs.get .rsp + 96#64)) :
    LinkedExecution base au s (rangeEvents stepLoopCode s) (stepped s) := by
  obtain ⟨pcs, states, events⟩ := counterCode_at s live
  have granted : RangeReady expand base au 0x1bd s stepLoopCode := by
    refine range_ready_of_events step_loop_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_
      (fun t ht => ⟨(states t ht).1, (states t ht).2.trans df⟩) ?_
    · unfold stepLoopCode
      hmac_x86_known
    · simpa only [pc] using pcs
    · rw [events]
      intro e observed operand seen p hit
      have h := And.intro observed seen
      simp only [staticEvents, stepLoopCode, rangeAddresses, List.zip_cons_cons, List.zip_nil_left,
        List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ⟨atPC | atPC | atPC, seen⟩ <;> rw [atPC] at seen
      all_goals try exact False.elim (List.not_mem_nil seen)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact word_rights au false _ read p hit
      · exact word_rights au true _ write p hit
  exact linked_ready_range_executes expand base au 0x1bd s stepLoopCode (by simp [localBodies])
    image (fun j hj => (text j hj).2.2) granted

theorem success_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x1cb#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au) :
    LinkedExecution base au s (rangeEvents successCode s) (successState s) := by
  have granted : RangeReady expand base au 0x1cb s successCode := by
    refine range_ready_of_events success_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
    · unfold successCode
      hmac_x86_known
    · simp only [successCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, pc]
    · simp [successCode, rangeStates, live, df]
    · intro e observed a seen
      rw [List.mem_singleton.mp observed] at seen
      exact False.elim (List.not_mem_nil seen)
  rw [← success_effect s live]
  exact linked_ready_range_executes expand base au 0x1cb s successCode (by simp [localBodies])
    image (fun j hj => (text j hj).2.2) granted

end Crypto.HKDFSHA256.X86_64
