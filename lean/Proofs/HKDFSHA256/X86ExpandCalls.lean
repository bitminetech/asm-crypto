import Proofs.HKDFSHA256.X86ExpandFrame
import Proofs.HMACSHA256.X86EntryTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress decodeRange LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies
  direct_call move_reg lea_stack WriteWord word_rights key finish localAccesses)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def keyCallCode : List Instr := [
  ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
  ⟨.call (.rel 370#64), 5⟩]

def finishCallCode : List Instr := [
  ⟨.lea .q .rdi {base := some .r12, disp := 8#64}, 5⟩,
  ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
  ⟨.lea .q .rdx {base := some .rsp, disp := 64#64}, 5⟩,
  ⟨.call (.rel 167#64), 5⟩]

theorem key_call_decoded : decodeRange expand 0x66 2 = some keyCallCode := by decide +kernel
theorem finish_call_decoded : decodeRange expand 0x187 4 = some finishCallCode := by decide +kernel

def expandKeyState (base : Val) (s : Cpu) : Cpu :=
  let args := {s with regs := s.regs.set .rsi (s.regs.get .rsp)}
  (args.push .q (routineAddress base expand + 0x6e#64)).setRip (routineAddress base key)

def expandFinishState (base : Val) (s : Cpu) : Cpu :=
  let args := ((s.regs.set .rdi (s.regs.get .r12 + 8#64)).set .rsi (s.regs.get .rsp)).set
    .rdx (s.regs.get .rsp + 64#64)
  ({s with regs := args}.push .q (routineAddress base expand + 0x199#64)).setRip (routineAddress base finish)

private theorem lea_scratch (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.lea .q .rdi {base := some .r12, disp := 8#64}, 5⟩ s =
      {s with regs := s.regs.set .rdi (s.regs.get .r12 + 8#64), rip := s.rip + 5#64} := by
  simp [X86.step, Cpu.stopped, live, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView]

private theorem key_site (base : Val) :
    routineAddress base expand + 0x6e#64 + 370#64 = routineAddress base key := by
  have offset : BitVec.ofInt 64 expand.offset + (0x6e#64 + 370#64) = BitVec.ofInt 64 key.offset := by decide +kernel
  simp only [routineAddress, BitVec.add_assoc, offset]

private theorem finish_site (base : Val) :
    routineAddress base expand + 0x199#64 + 167#64 = routineAddress base finish := by
  have offset : BitVec.ofInt 64 expand.offset + (0x199#64 + 167#64) = BitVec.ofInt 64 finish.offset := by decide +kernel
  simp only [routineAddress, BitVec.add_assoc, offset]

theorem expand_key_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x66#64) (live : s.ms = none) (direction : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base authority)
    (target : canonical (routineAddress base key) = true) (push : WriteWord authority (s.regs.get .rsp - 8#64)) :
    LinkedExecution base authority s (rangeEvents keyCallCode s) (expandKeyState base s) := by
  have ready : RangeReady expand base authority 0x66 s keyCallCode := by
    refine range_ready_of_events key_call_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) ?_ ?_ ?_
    · unfold keyCallCode
      hmac_x86_known
    · simp only [keyCallCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, move_reg, live, pc, BitVec.add_assoc]
    · simp [keyCallCode, rangeStates, move_reg, live, direction]
    · intro e seen access reported p hit
      have h := And.intro seen reported
      simp (config := {decide := true}) only [keyCallCode, rangeEvents, localAccesses, dataAccesses, operandAccess,
        live, move_reg, Regs.get_set_ne, List.cons_append, List.nil_append, List.append_nil,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ⟨h | h, reported⟩ <;> rw [h] at reported
      · exact False.elim (List.not_mem_nil reported)
      · obtain rfl := List.mem_singleton.mp reported
        exact word_rights authority true _ push p hit
  have effect : X86.run keyCallCode s = expandKeyState base s := by
    let args : Cpu :=
      {s with regs := s.regs.set .rsi (s.regs.get .rsp), rip := s.rip + 3#64}
    have addr : args.rip + 5#64 = routineAddress base expand + 0x6e#64 := by
      change s.rip + 3#64 + 5#64 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have jump : canonical (args.rip + 5#64 + 370#64) = true := by
      rwa [addr, key_site]
    simp only [keyCallCode, X86.run, List.foldl_cons, List.foldl_nil, move_reg _ _ _ _ live]
    change X86.step ⟨.call (.rel 370#64), 5⟩ args = _
    rw [direct_call args 370#64 live jump, addr, key_site]
    rfl
  exact effect ▸ linked_ready_range_executes expand base authority 0x66 s keyCallCode
    (by simp [localBodies]) image (fun i hi => (text i hi).2.2) ready

theorem expand_finish_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x187#64) (live : s.ms = none) (direction : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base authority)
    (target : canonical (routineAddress base finish) = true) (push : WriteWord authority (s.regs.get .rsp - 8#64)) :
    LinkedExecution base authority s (rangeEvents finishCallCode s) (expandFinishState base s) := by
  have ready : RangeReady expand base authority 0x187 s finishCallCode := by
    refine range_ready_of_events finish_call_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) ?_ ?_ ?_
    · unfold finishCallCode
      hmac_x86_known
    · simp only [finishCallCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, lea_scratch,
        lea_stack, move_reg, live, pc, BitVec.add_assoc]
    · simp [finishCallCode, rangeStates, lea_scratch, lea_stack, move_reg, live, direction]
    · intro e seen access reported p hit
      have h := And.intro seen reported
      simp (config := {decide := true}) only [finishCallCode, rangeEvents, localAccesses, dataAccesses, operandAccess,
        live, lea_scratch, move_reg, lea_stack, Regs.get_set_ne, List.cons_append, List.nil_append, List.append_nil,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ⟨h | h | h | h, reported⟩ <;> rw [h] at reported
      all_goals try exact False.elim (List.not_mem_nil reported)
      obtain rfl := List.mem_singleton.mp reported
      exact word_rights authority true _ push p hit
  have effect : X86.run finishCallCode s = expandFinishState base s := by
    let args : Cpu :=
      {s with regs := ((s.regs.set .rdi (s.regs.get .r12 + 8#64)).set .rsi (s.regs.get .rsp)).set .rdx (s.regs.get .rsp + 64#64), rip := s.rip + 5#64 + 3#64 + 5#64, ms := none}
    have addr : args.rip + 5#64 = routineAddress base expand + 0x199#64 := by
      change s.rip + 5#64 + 3#64 + 5#64 + 5#64 = _
      simp only [pc, BitVec.add_assoc]
      rfl
    have jump : canonical (args.rip + 5#64 + 167#64) = true := by
      rwa [addr, finish_site]
    simp (config := {decide := true}) only [finishCallCode, X86.run, List.foldl_cons, List.foldl_nil,
      lea_scratch _ live, move_reg, lea_stack, live, Regs.get_set_ne]
    change X86.step ⟨.call (.rel 167#64), 5⟩ args = _
    rw [direct_call args 167#64 rfl jump, addr, finish_site]
    simp only [expandFinishState, args, Cpu.push, Cpu.setRip, Cpu.writeMem, Cpu.setReg, live]
  exact effect ▸ linked_ready_range_executes expand base authority 0x187 s finishCallCode
    (by simp [localBodies]) image (fun i hi => (text i hi).2.2) ready

end Crypto.HKDFSHA256.X86_64
