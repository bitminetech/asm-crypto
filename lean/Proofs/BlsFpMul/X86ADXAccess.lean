import Proofs.BlsFpMul.X86ADXOperands
import Proofs.BlsFpMul.X86ADXFrame

namespace Crypto.BlsFpMul.X86_64.ADX

open Crypto.BlsFpMul.X86_64
open Crypto.BlsFpMul.X86_64.StandardCall (entry clearStatus releaseSlot remainingPops leaveHead popped head_effect)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

open X86

open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (linear)
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.Poly1305.X86_64 (execute_live_before loadWord load_word_effect)
open Crypto.HMACSHA256.X86_64 (saveRegister popInstruction restoreSlot pop_step)

def pushInstruction (regLen : GPR × Nat) : Instr := ⟨.push .q (.reg regLen.1), regLen.2⟩

theorem call_push_step (s : Cpu) (p : GPR × Nat) (live : s.ms = none) :
    X86.step (pushInstruction p) s = saveRegister s p := by
  simpa [pushInstruction, X86.run] using Crypto.HMACSHA256.X86_64.run_save_registers [p] s live

private theorem one_grant {authority : Authority} {s : Cpu} {op : Instr} {a : DataAccess}
    (observed : dataAccesses s op = some [a]) (permit : DataPermitted authority a) :
    DataGrants authority [op] s := by
  exact ⟨⟨[a], observed, fun b hb => List.mem_singleton.mp hb ▸ permit⟩, trivial⟩

private theorem push_grants {authority : Authority} (slots : List (GPR × Nat)) (bottom : Val) (s : Cpu)
    (live : s.ms = none) (stack : s.regs.get .rsp = bottom + BitVec.ofNat 64 (8 * slots.length))
    (rights : ∀ off, off + 8 ≤ 8 * slots.length →
      DataPermitted authority ⟨true, bottom + BitVec.ofNat 64 off, 8⟩) :
    DataGrants authority (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot tail ih =>
    have address : s.regs.get .rsp - 8#64 = bottom + BitVec.ofNat 64 (8 * tail.length) := by
      rw [stack, List.length_cons, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have next := call_push_step s slot live
    rw [List.map_cons, ← List.singleton_append, data_grants_append]
    refine ⟨one_grant (a := ⟨true, s.regs.get .rsp - 8#64, 8⟩) rfl ?_, ?_⟩
    · rw [address]
      exact rights _ (by simp [Nat.mul_add])
    · change DataGrants authority (tail.map pushInstruction) (X86.step (pushInstruction slot) s)
      rw [next]
      have nextStack : (saveRegister s slot).regs.get .rsp = bottom + BitVec.ofNat 64 (8 * tail.length) := by
        simpa only [saveRegister, Regs.get_set_same] using address
      exact ih _ live nextStack (fun off fit => rights off (by simp only [List.length_cons]; omega))

private theorem push_observe (slots : List (GPR × Nat)) {s t : Cpu} (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    observe (slots.map pushInstruction) s = observe (slots.map pushInstruction) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot tail ih =>
    simp only [List.map_cons, observe, call_push_step s slot live, call_push_step t slot live']
    have obs (a : Cpu) : dataAccesses a (pushInstruction slot) = some [⟨true, a.regs.get .rsp - 8#64, 8⟩] := rfl
    rw [obs, obs, pc, sp]
    congr 1
    apply ih (s := saveRegister s slot) (t := saveRegister t slot) live live'
    · simp [saveRegister, pc]
    · simp [saveRegister, sp, Regs.get_set_same]



private theorem pop_stack (s : Cpu) (slot : GPR × Nat) (safe : slot.1 ≠ .rsp) :
    (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
  rw [restoreSlot, Regs.get_set_ne _ _ _ _ safe, Regs.get_set_same]

private theorem restore_grants {authority : Authority} (slots : List (GPR × Nat)) (bottom : Val) (off : Nat) (s : Cpu)
    (live : s.ms = none) (stack : s.regs.get .rsp = bottom + BitVec.ofNat 64 off)
    (safe : ∀ r ∈ slots, r.1 ≠ .rsp) (aligned : off % 8 = 0)
    (rights : ∀ j, off ≤ j → j % 8 = 0 → j + 8 ≤ off + 8 * slots.length + 8 →
      DataPermitted authority ⟨false, bottom + BitVec.ofNat 64 j, 8⟩) :
    DataGrants authority (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s off with
  | nil =>
    exact one_grant (a := ⟨false, s.regs.get .rsp, 8⟩) rfl (stack ▸ rights off le_rfl aligned (by simp))
  | cons slot tail ih =>
    have granted : DataPermitted authority ⟨false, s.regs.get .rsp, 8⟩ := by
      rw [stack]
      exact rights off le_rfl aligned (by omega)
    simp only [List.map_cons, List.cons_append]
    have next := pop_step s slot live
    refine ⟨⟨_, rfl, fun a member => List.mem_singleton.mp member ▸ granted⟩, ?_⟩
    rw [next]
    apply ih (off + 8) (restoreSlot s slot) live
    · rw [pop_stack s slot (safe _ List.mem_cons_self), stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    · intro r member
      exact safe r (List.mem_cons_of_mem _ member)
    · omega
    · intro j start alignment extent
      exact rights j (by omega) alignment (by simp only [List.length_cons]; omega)

private theorem restore_observe (slots : List (GPR × Nat)) {s t : Cpu} (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (safe : ∀ r ∈ slots, r.1 ≠ .rsp) :
    observe (slots.map popInstruction ++ [returnInstr]) s = observe (slots.map popInstruction ++ [returnInstr]) t := by
  induction slots generalizing s t with
  | nil =>
    simp only [List.map_nil, List.nil_append, observe]
    have get (a : Cpu) : dataAccesses a returnInstr = some [⟨false, a.regs.get .rsp, 8⟩] := rfl
    rw [get, get, pc, sp]
  | cons slot tail ih =>
    simp only [List.map_cons, List.cons_append, observe, pop_step _ _ live, pop_step _ _ live']
    have get (a : Cpu) : dataAccesses a (popInstruction slot) = some [⟨false, a.regs.get .rsp, 8⟩] := rfl
    rw [get, get, pc, sp]
    congr 1
    apply ih (s := restoreSlot s slot) (t := restoreSlot t slot) live live'
    · simp [restoreSlot, pc]
    · rw [pop_stack s slot (safe _ List.mem_cons_self), pop_stack t slot (safe _ List.mem_cons_self), sp]
    · exact fun r member => safe r (List.mem_cons_of_mem _ member)

private theorem restore_safe : ∀ slot ∈ remainingPops, slot.1 ≠ .rsp := by decide +kernel

def reloadPointer : Instr := loadWord .rdi .rsp 0 4

private theorem write_split : stores = reloadPointer :: stores.tail := by decide +kernel

private theorem execute_one (i : Instr) (tail : List Instr) (s : Cpu) :
    execute (i :: tail) s = execute tail (X86.step i s) := rfl

private theorem execute_stores (s : Cpu) :
    execute stores s = execute stores.tail (X86.step reloadPointer s) := rfl

attribute [local irreducible] execute

private theorem reload_access (s : Cpu) : dataAccesses s reloadPointer = some [⟨false, s.regs.get .rsp, 8⟩] := by
  simp [reloadPointer, dataAccesses, Crypto.Kzg.FrMul.X86_64.dataAccesses, loadWord, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

private theorem reload_result (s : Cpu) (live : s.ms = none) :
    (X86.step reloadPointer s).regs.get .rdi = outputAddress s ∧ (X86.step reloadPointer s).rip = s.rip + 4#64 := by
  rw [reloadPointer, load_word_effect _ _ _ _ _ live]
  simp [outputAddress, Regs.get_set_same]

private theorem walk_pc_local (s : Cpu) (ops : List Instr)
    (straight : ops.all (fun i => instructionAllowed i.op && linear i) = true)
    (live : (execute ops s).ms = none) : (execute ops s).rip = s.rip + BitVec.ofNat 64 (codeSpan ops) := by
  induction ops generalizing s with
  | nil => simp [codeSpan, execute]
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at straight
    have before := execute_live_before (i :: tail) s live
    have liveTail : (execute tail (X86.step i s)).ms = none := by rw [← execute_one]; exact live
    have afterward := execute_live_before tail (X86.step i s) liveTail
    have advance := (allowed_form straight.1.1).next_pc before afterward straight.1.2
    rw [execute_one, ih (X86.step i s) straight.2 liveTail, advance, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [codeSpan, List.map_cons, List.sum_cons]

theorem reduced_pc {s : Cpu} {base : Val} (input : Inputs s base) :
    (reducedState s).rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode) := by
  have rounds := round_result s base input
  obtain ⟨_, _, live, _⟩ := numeric_result s base input
  change (execute reductionCode _).rip = _
  rw [walk_pc_local _ _ (by decide +kernel) live, rounds.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem written_pc {s : Cpu} {base : Val} (input : Inputs s base) :
    (writtenState s).rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode + 27) := by
  obtain ⟨_, _, live, _⟩ := numeric_result s base input
  obtain ⟨_, _, pc, _⟩ := write_effect (reducedState s) live
  change (execute stores (reducedState s)).rip = _
  rw [pc, reduced_pc input, BitVec.add_assoc, ← BitVec.ofNat_add]

structure CallGrants (a : Authority) (base : Val) (s : Cpu) : Prop where
  left : ∀ off width, off + width ≤ 48 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, width⟩
  right : ∀ off width, off + width ≤ 48 → DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, width⟩
  result : ∀ off width, off + width ≤ 48 → DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 off, width⟩
  scratchRead : ∀ off, off + 8 ≤ 56 → DataPermitted a ⟨false, savedBase s + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 56 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩
  link : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩
  pool : ∀ off width, Standard.x86ADXModulusOffset ≤ off → off + width ≤ Standard.x86ADXModulusOffset + 56 →
    DataPermitted a ⟨false, base + BitVec.ofNat 64 off, width⟩

private theorem dest_pointer {s : Cpu} {base : Val} (input : Inputs s base) : outputAddress (reducedState s) = s.regs.get .rdx := by
  obtain ⟨_, memory, _, sp⟩ := numeric_result s base input
  rw [outputAddress, show (reducedState s).mem = (afterSave s).mem from memory,
    show (reducedState s).regs.get .rsp = savedBase s from sp]
  exact (saved_frame s).destination

private theorem write_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a stores (reducedState s) := by
  obtain ⟨_, _, alive, sp⟩ := numeric_result s base input
  let reduced := reducedState s
  let loaded := X86.step reloadPointer reduced
  have ptr : loaded.regs.get .rdi = s.regs.get .rdx := (reload_result reduced alive).1.trans (dest_pointer input)
  have pc : loaded.rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode + 4) := by
    rw [(reload_result reduced alive).2, reduced_pc input, BitVec.add_assoc, ← BitVec.ofNat_add]
  have grant : BodyRights a base outputWindows false loaded := by
    refine ⟨?_, by simp⟩
    intro w member off width fits
    obtain rfl : w = ⟨.rdi, true, 48⟩ := List.mem_singleton.mp member
    simpa only [ptr] using allowed.result off width fits
  have liveTail : (execute stores.tail loaded).ms = none := by
    have final := (written_output s base input).live
    change (execute stores reduced).ms = none at final
    rw [execute_stores] at final
    exact final
  rw [write_split]
  refine ⟨⟨_, reload_access reduced, fun d member => List.mem_singleton.mp member ▸ ?_⟩,
    store_grants grant pc liveTail⟩
  change DataPermitted a ⟨false, reduced.regs.get .rsp, 8⟩
  rw [show reduced.regs.get .rsp = savedBase s from sp]
  simpa using allowed.scratchRead 0 (by decide)


def adjustStack : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
def adjusted (s : Cpu) : Cpu := X86.step adjustStack (savedSix s)

private theorem entry_shape : entry = (stackSlots.take 6).map pushInstruction ++ [adjustStack] ++ entrySetup := by
  decide +kernel

private theorem adjustment (s : Cpu) (live : s.ms = none) :
    (adjusted s).regs.get .rsp = savedBase s ∧ (adjusted s).rip = s.rip + 14#64 ∧ (adjusted s).ms = none := by
  have savedLive : (savedSix s).ms = none := by simpa [savedSix, StandardCall.savedSix, stackSlots, saveRegister] using live
  change (X86.step adjustStack (savedSix s)).regs.get .rsp = _ ∧
    (X86.step adjustStack (savedSix s)).rip = _ ∧ (X86.step adjustStack (savedSix s)).ms = none
  rw [adjustStack, Crypto.P256.ModAdd.X86_64.step_sub_operand _ _ _ _ savedLive]
  simp (config := {decide := true}) [savedSix, StandardCall.savedSix, stackSlots, saveRegister, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.getReg,
    Cpu.readOperand, Value.trunc_q, Value.writeView_q, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, BitVec.sub_sub, savedBase, Crypto.P256.ModAdd.subWord, Crypto.Poly1305.addWord_result,
    BitVec.sub_eq_add_neg, live]
  all_goals decide

private theorem adjusted_execution (s : Cpu) (live : s.ms = none) :
    execute ((stackSlots.take 6).map pushInstruction ++ [adjustStack]) s = adjusted s := by
  rw [execute_append]
  have h : execute ((stackSlots.take 6).map pushInstruction) s = savedSix s := by
    simpa [savedSix, pushInstruction, execute, X86.run] using Crypto.HMACSHA256.X86_64.run_save_registers (stackSlots.take 6) s live
  rw [h]
  simp [execute, adjusted]

private theorem setup_live (s : Cpu) (live : s.ms = none) : (execute entrySetup (adjusted s)).ms = none := by
  have frame := entry_effect s live
  rw [entry_shape, execute_append, adjusted_execution s live] at frame
  exact frame.live


private theorem saved_execution (s : Cpu) (live : s.ms = none) :
    execute ((stackSlots.take 6).map pushInstruction) s = savedSix s := by
  simpa [savedSix, pushInstruction, execute, X86.run] using
    Crypto.HMACSHA256.X86_64.run_save_registers (stackSlots.take 6) s live

private theorem entry_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a entry s := by
  have state := adjustment s input.live
  have rights : BodyRights a base entryWindows false (adjusted s) := by
    refine ⟨?_, by simp⟩
    intro w member off width fits
    obtain rfl : w = ⟨.rsp, true, 8⟩ := List.mem_singleton.mp member
    have bound : off + width ≤ 8 := fits
    have full := allowed.scratchWrite 0 (by decide)
    intro p member
    apply full
    rcases member with ⟨j, small, rfl⟩
    change j < width at small
    refine ⟨off + j, by change off + j < 8; omega, ?_⟩
    simp only [state.1, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_zero]
  rw [entry_shape, data_grants_append, data_grants_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply push_grants (stackSlots.take 6) (savedBase s + 8#64) s input.live
    · simp [savedBase, stackSlots, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · intro off fits
      have grant := allowed.scratchWrite (off + 8) (by simp [stackSlots] at fits; omega)
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] using grant
  · rw [saved_execution s input.live]
    exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  · rw [adjusted_execution s input.live]
    exact entry_setup_grants rights (by rw [state.2.1, input.entry]) (setup_live s input.live)


structure PublicPointers (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  result : s.regs.get .rdx = t.regs.get .rdx
  left : s.regs.get .rdi = t.regs.get .rdi
  right : s.regs.get .rsi = t.regs.get .rsi

private theorem trace_entry {s t : Cpu} {base : Val} (a : Inputs s base) (b : Inputs t base)
    (same : PublicPointers s t) : observe entry s = observe entry t := by
  have x := adjustment s a.live
  have y := adjustment t b.live
  have setup := entry_setup_observe (s := adjusted s) (t := adjusted t)
    (by rw [x.1, y.1, savedBase, savedBase, same.stack])
    (by rw [x.2.1, a.entry]) (by rw [y.2.1, b.entry]) (setup_live s a.live) (setup_live t b.live)
  rw [entry_shape, observe_append, observe_append, observe_append, observe_append,
    saved_execution s a.live, saved_execution t b.live]
  have pre := push_observe (stackSlots.take 6) a.live b.live (a.entry.trans b.entry.symm) same.stack
  rw [pre]
  have mid : observe [adjustStack] (savedSix s) = observe [adjustStack] (savedSix t) := by
    simp [observe, adjustStack, dataAccesses, Crypto.Kzg.FrMul.X86_64.dataAccesses, Crypto.P256.ModAdd.X86_64.dataAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, savedSix, StandardCall.savedSix, stackSlots, saveRegister, a.entry, b.entry, BitVec.add_assoc]
  rw [mid]
  rw [adjusted_execution s a.live, adjusted_execution t b.live, setup]


private theorem leave_shape : StandardCall.leave = [clearStatus, releaseSlot] ++ remainingPops.map popInstruction ++ [returnInstr] := by
  decide +kernel

private theorem head_grants (a : Authority) (s : Cpu) : DataGrants a [clearStatus, releaseSlot] s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

private theorem restored_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a StandardCall.leave (writtenState s) := by
  have frame := written_output s base input
  have head := head_effect (writtenState s) frame.live
  rw [leave_shape, List.append_assoc, data_grants_append]
  refine ⟨head_grants a _, ?_⟩
  change DataGrants a (remainingPops.map popInstruction ++ [returnInstr]) (leaveHead (writtenState s))
  apply restore_grants remainingPops (savedBase s) 8 (leaveHead (writtenState s)) head.2.2.2
    (by rw [head.1, frame.stack]) restore_safe (by decide)
  intro off _ aligned extent
  have fits : off + 8 ≤ 64 := by simpa [remainingPops, stackSlots] using extent
  by_cases privateSlot : off + 8 ≤ 56
  · exact allowed.scratchRead off privateSlot
  · have layout : off = 56 := by omega
    rw [layout, show savedBase s + BitVec.ofNat 64 56 = s.regs.get .rsp from BitVec.sub_add_cancel ..]
    exact allowed.link


theorem call_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a stagedCode s := by
  have init := entry_effect s input.live
  have rounds := round_result s base input
  obtain ⟨_, _, live, _⟩ := numeric_result s base input
  have win : BodyRights a base operandWindows true (execute entry s) := by
    refine ⟨?_, fun _ => allowed.pool⟩
    intro w member off width fits
    simp only [operandWindows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simpa only [init.input] using allowed.left off width fits
    · simpa only [init.pair] using allowed.right off width fits
  simp only [serial_partition, data_grants_append, execute_append]
  exact ⟨⟨⟨⟨entry_grants input allowed, rounds_grants win (input.entry ▸ init.pc) rounds.live⟩,
    reduction_grants ⟨by simp, fun _ => allowed.pool⟩ rounds.pc live⟩, write_grants input allowed⟩,
    restored_grants input allowed⟩


private theorem trace_write {s t : Cpu} {base : Val} (a : Inputs s base) (b : Inputs t base)
    (same : PublicPointers s t) : observe stores (reducedState s) = observe stores (reducedState t) := by
  obtain ⟨_, _, alive, sp⟩ := numeric_result s base a
  obtain ⟨_, _, alive', sp'⟩ := numeric_result t base b
  let initial := reducedState s
  let initial' := reducedState t
  let loaded := X86.step reloadPointer initial
  let loaded' := X86.step reloadPointer initial'
  have address : initial.regs.get .rsp = initial'.regs.get .rsp := by
    rw [show initial.regs.get .rsp = savedBase s from sp, show initial'.regs.get .rsp = savedBase t from sp', savedBase,
      savedBase, same.stack]
  have ptr : loaded.regs.get .rdi = loaded'.regs.get .rdi := by
    rw [show loaded.regs.get .rdi = outputAddress initial from (reload_result initial alive).1,
      show loaded'.regs.get .rdi = outputAddress initial' from (reload_result initial' alive').1,
      dest_pointer a, dest_pointer b, same.result]
  have pc : loaded.rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode + 4) := by
    rw [show loaded.rip = initial.rip + 4#64 from (reload_result initial alive).2, reduced_pc a,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have pc' : loaded'.rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode + 4) := by
    rw [show loaded'.rip = initial'.rip + 4#64 from (reload_result initial' alive').2, reduced_pc b,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have liveTail : (execute stores.tail loaded).ms = none := by
    have final := (written_output s base a).live
    change (execute stores initial).ms = none at final
    rw [execute_stores] at final
    exact final
  have liveTail' : (execute stores.tail loaded').ms = none := by
    have final := (written_output t base b).live
    change (execute stores initial').ms = none at final
    rw [execute_stores] at final
    exact final
  rw [write_split]
  simp only [observe, reload_access, reduced_pc a, reduced_pc b]
  rw [show (reducedState s).regs.get .rsp = (reducedState t).regs.get .rsp from address,
    store_observe ptr pc pc' liveTail liveTail']


theorem public_trace {s t : Cpu} {base : Val} (a : Inputs s base) (b : Inputs t base) (same : PublicPointers s t) :
    observe stagedCode s = observe stagedCode t := by
  have init := entry_effect s a.live
  have init' := entry_effect t b.live
  have rounds := round_result s base a
  have rounds' := round_result t base b
  have wrote := written_output s base a
  have wrote' := written_output t base b
  obtain ⟨_, _, live, _⟩ := numeric_result s base a
  obtain ⟨_, _, live', _⟩ := numeric_result t base b
  have wins (w : AddressWindow) (member : w ∈ operandWindows) :
      (execute entry s).regs.get w.reg = (execute entry t).regs.get w.reg := by
    simp only [operandWindows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact init.input.trans (same.left.trans init'.input.symm)
    · exact init.pair.trans (same.right.trans init'.pair.symm)
  have after : observe StandardCall.leave (writtenState s) = observe StandardCall.leave (writtenState t) := by
    let left := writtenState s
    let right := writtenState t
    have hl := head_effect left wrote.live
    have hr := head_effect right wrote'.live
    have stack : (leaveHead left).regs.get .rsp = (leaveHead right).regs.get .rsp := by
      rw [hl.1, hr.1, wrote.stack, wrote'.stack, savedBase, savedBase, same.stack]
    have pcLeft : (leaveHead left).rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode + 27 + 6) := by
      rw [leaveHead, walk_pc _ _ (by decide +kernel) hl.2.2.2, written_pc a, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have pcRight : (leaveHead right).rip = base + BitVec.ofNat 64 (1967 + codeSpan reductionCode + 27 + 6) := by
      rw [leaveHead, walk_pc _ _ (by decide +kernel) hr.2.2.2, written_pc b, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [leave_shape, List.append_assoc, observe_append, observe_append]
    rw [leave_head_observe (written_pc a) (written_pc b) hl.2.2.2 hr.2.2.2]
    have tails := restore_observe remainingPops hl.2.2.2 hr.2.2.2 (pcLeft.trans pcRight.symm) stack restore_safe
    simp only [observe_append, leaveHead] at tails
    rw [tails]
    simp only [observe_append]
    rfl
  rw [serial_partition]
  simp only [observe_append, execute_append]
  change observe entry s ++ observe (roundSequence 48 roundPlan) (execute entry s) ++
      observe reductionCode (execute (roundSequence 48 roundPlan) (execute entry s)) ++
      observe stores (reducedState s) ++ observe StandardCall.leave (writtenState s) =
    observe entry t ++ observe (roundSequence 48 roundPlan) (execute entry t) ++
      observe reductionCode (execute (roundSequence 48 roundPlan) (execute entry t)) ++
      observe stores (reducedState t) ++ observe StandardCall.leave (writtenState t)
  rw [trace_entry a b same, rounds_observe wins (a.entry ▸ init.pc) (b.entry ▸ init'.pc) rounds.live rounds'.live,
    reduction_observe rounds.pc rounds'.pc live live', trace_write a b same, after]


end Crypto.BlsFpMul.X86_64.ADX
