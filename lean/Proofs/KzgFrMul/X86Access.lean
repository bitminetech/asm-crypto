import Proofs.KzgFrMul.X86Operands

namespace Crypto.Kzg.FrMul.X86_64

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

private theorem push_program : pushCode = stackSlots.map pushInstruction := by decide +kernel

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

private theorem restore_safe : ∀ slot ∈ stackSlots.reverse, slot.1 ≠ .rsp := by decide +kernel

def reloadPointer : Instr := loadWord .rdi .rsp 0 4

private theorem write_split : writeOutput = reloadPointer :: writeOutput.tail := by decide +kernel

private theorem execute_one (i : Instr) (tail : List Instr) (s : Cpu) :
    execute (i :: tail) s = execute tail (X86.step i s) := rfl

private theorem execute_append (left right : List Instr) (s : Cpu) :
    execute (left ++ right) s = execute right (execute left s) := by simp only [execute, List.foldl_append]

private theorem execute_stores (s : Cpu) :
    execute writeOutput s = execute writeOutput.tail (X86.step reloadPointer s) := rfl

attribute [local irreducible] execute

private theorem reload_access (s : Cpu) : dataAccesses s reloadPointer = some [⟨false, s.regs.get .rsp, 8⟩] := by
  simp [reloadPointer, dataAccesses, loadWord, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

private theorem reload_result (s : Cpu) (live : s.ms = none) :
    (X86.step reloadPointer s).regs.get .rdi = outputAddress s ∧ (X86.step reloadPointer s).rip = s.rip + 4#64 := by
  rw [reloadPointer, load_word_effect _ _ _ _ _ live]
  simp [outputAddress, Regs.get_set_same]

def codeSpan (ops : List Instr) : Nat := (ops.map Instr.len).sum

private theorem walk_pc (s : Cpu) (ops : List Instr)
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
    (reducedState s).rip = base + BitVec.ofNat 64 (944 + codeSpan reductionCode) := by
  have rounds := round_result s base input
  obtain ⟨_, _, live, _, _, _⟩ := numeric_result s base input
  change (execute reductionCode _).rip = _
  rw [walk_pc _ _ (by decide +kernel) live, rounds.pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem written_pc {s : Cpu} {base : Val} (input : Inputs s base) :
    (writtenState s).rip = base + BitVec.ofNat 64 (944 + codeSpan reductionCode + 19) := by
  obtain ⟨_, _, live, _, _, _⟩ := numeric_result s base input
  obtain ⟨_, _, pc, _, _, _⟩ := write_effect (reducedState s) live
  change (execute writeOutput (reducedState s)).rip = _
  rw [pc, reduced_pc input, BitVec.add_assoc, ← BitVec.ofNat_add]

structure CallGrants (a : Authority) (base : Val) (s : Cpu) : Prop where
  left : ∀ off width, off + width ≤ 32 → DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, width⟩
  right : ∀ off width, off + width ≤ 32 → DataPermitted a ⟨false, s.regs.get .rdx + BitVec.ofNat 64 off, width⟩
  result : ∀ off width, off + width ≤ 32 → DataPermitted a ⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, width⟩
  scratchRead : ∀ off, off + 8 ≤ 40 → DataPermitted a ⟨false, savedBase s + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 40 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩
  link : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩
  pool : ∀ off width, x86ModulusOffset ≤ off → off + width ≤ x86ModulusOffset + 40 →
    DataPermitted a ⟨false, base + BitVec.ofNat 64 off, width⟩

private theorem dest_pointer {s : Cpu} {base : Val} (input : Inputs s base) : outputAddress (reducedState s) = s.regs.get .rdi := by
  obtain ⟨_, memory, _, sp, _, _⟩ := numeric_result s base input
  rw [outputAddress, show (reducedState s).mem = (pushed s).mem from memory,
    show (reducedState s).regs.get .rsp = savedBase s from sp]
  exact (saved_frame s).destination

private theorem entry_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a entry s := by
  rw [entry, data_grants_append]
  constructor
  · rw [push_program]
    exact push_grants stackSlots (savedBase s) s input.live (by simp [savedBase, stackSlots, BitVec.sub_add_cancel])
      allowed.scratchWrite
  · rw [stack_saves s input.live]
    have ⟨_, pc, alive, _⟩ := saved_state s
    exact setup_grants (input.entry ▸ pc) (setup_effect _ (alive.trans input.live)).live

private theorem write_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a writeOutput (reducedState s) := by
  obtain ⟨_, _, alive, sp, _, _⟩ := numeric_result s base input
  let reduced := reducedState s
  let loaded := X86.step reloadPointer reduced
  have ptr : loaded.regs.get .rdi = s.regs.get .rdi := (reload_result reduced alive).1.trans (dest_pointer input)
  have pc : loaded.rip = base + BitVec.ofNat 64 (944 + codeSpan reductionCode + 4) := by
    rw [(reload_result reduced alive).2, reduced_pc input, BitVec.add_assoc, ← BitVec.ofNat_add]
  have grant : BodyRights a base outputWindows false loaded := by
    refine ⟨?_, by simp⟩
    intro w member off width fits
    obtain rfl : w = ⟨.rdi, true, 32⟩ := List.mem_singleton.mp member
    simpa only [ptr] using allowed.result off width fits
  have liveTail : (execute writeOutput.tail loaded).ms = none := by
    have final := (written_output s base input).live
    change (execute writeOutput reduced).ms = none at final
    rw [execute_stores] at final
    exact final
  rw [write_split]
  refine ⟨⟨_, reload_access reduced, fun d member => List.mem_singleton.mp member ▸ ?_⟩,
    store_grants grant pc liveTail⟩
  change DataPermitted a ⟨false, reduced.regs.get .rsp, 8⟩
  rw [show reduced.regs.get .rsp = savedBase s from sp]
  simpa using allowed.scratchRead 0 (by decide)

private theorem restored_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a restore (writtenState s) := by
  have frame := written_output s base input
  apply restore_grants stackSlots.reverse (savedBase s) 0 (writtenState s) frame.live (by simpa using frame.stack) restore_safe (by decide)
  intro off _ aligned extent
  have fits : off + 8 ≤ 48 := extent
  by_cases privateSlot : off + 8 ≤ 40
  · exact allowed.scratchRead off privateSlot
  · have layout : off = 40 := by omega
    rw [layout, show savedBase s + BitVec.ofNat 64 40 = s.regs.get .rsp from BitVec.sub_add_cancel ..]
    exact allowed.link

theorem call_grants {s : Cpu} {base : Val} {a : Authority} (input : Inputs s base)
    (allowed : CallGrants a base s) : DataGrants a program s := by
  have init := entry_effect s input.live
  have rounds := round_result s base input
  obtain ⟨_, _, live, _, _, _⟩ := numeric_result s base input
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

structure PublicPointers (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  result : s.regs.get .rdi = t.regs.get .rdi
  left : s.regs.get .rsi = t.regs.get .rsi
  right : s.regs.get .rdx = t.regs.get .rdx

private theorem trace_entry {s t : Cpu} {base : Val} (a : Inputs s base) (b : Inputs t base)
    (same : PublicPointers s t) : observe entry s = observe entry t := by
  rw [entry, observe_append, observe_append, stack_saves s a.live, stack_saves t b.live]
  have pre : observe pushCode s = observe pushCode t := by
    rw [push_program]
    exact push_observe stackSlots a.live b.live (a.entry.trans b.entry.symm) same.stack
  obtain ⟨_, pcA, liveA, _⟩ := saved_state s
  obtain ⟨_, pcB, liveB, _⟩ := saved_state t
  rw [pre, setup_observe (a.entry ▸ pcA) (b.entry ▸ pcB)
    (setup_effect _ (liveA.trans a.live)).live (setup_effect _ (liveB.trans b.live)).live]

private theorem trace_write {s t : Cpu} {base : Val} (a : Inputs s base) (b : Inputs t base)
    (same : PublicPointers s t) : observe writeOutput (reducedState s) = observe writeOutput (reducedState t) := by
  obtain ⟨_, _, alive, sp, _, _⟩ := numeric_result s base a
  obtain ⟨_, _, alive', sp', _, _⟩ := numeric_result t base b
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
  have pc : loaded.rip = base + BitVec.ofNat 64 (944 + codeSpan reductionCode + 4) := by
    rw [show loaded.rip = initial.rip + 4#64 from (reload_result initial alive).2, reduced_pc a,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have pc' : loaded'.rip = base + BitVec.ofNat 64 (944 + codeSpan reductionCode + 4) := by
    rw [show loaded'.rip = initial'.rip + 4#64 from (reload_result initial' alive').2, reduced_pc b,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have liveTail : (execute writeOutput.tail loaded).ms = none := by
    have final := (written_output s base a).live
    change (execute writeOutput initial).ms = none at final
    rw [execute_stores] at final
    exact final
  have liveTail' : (execute writeOutput.tail loaded').ms = none := by
    have final := (written_output t base b).live
    change (execute writeOutput initial').ms = none at final
    rw [execute_stores] at final
    exact final
  rw [write_split]
  simp only [observe, reload_access, reduced_pc a, reduced_pc b]
  rw [show (reducedState s).regs.get .rsp = (reducedState t).regs.get .rsp from address,
    store_observe ptr pc pc' liveTail liveTail']

theorem public_trace {s t : Cpu} {base : Val} (a : Inputs s base) (b : Inputs t base) (same : PublicPointers s t) :
    observe program s = observe program t := by
  have init := entry_effect s a.live
  have init' := entry_effect t b.live
  have rounds := round_result s base a
  have rounds' := round_result t base b
  have wrote := written_output s base a
  have wrote' := written_output t base b
  obtain ⟨_, _, live, _, _, _⟩ := numeric_result s base a
  obtain ⟨_, _, live', _, _, _⟩ := numeric_result t base b
  have wins (w : AddressWindow) (member : w ∈ operandWindows) :
      (execute entry s).regs.get w.reg = (execute entry t).regs.get w.reg := by
    simp only [operandWindows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact init.input.trans (same.left.trans init'.input.symm)
    · exact init.pair.trans (same.right.trans init'.pair.symm)
  have after : observe restore (writtenState s) = observe restore (writtenState t) := by
    have stack : (writtenState s).regs.get .rsp = (writtenState t).regs.get .rsp := by
      rw [wrote.stack, wrote'.stack, savedBase, savedBase, same.stack]
    exact restore_observe stackSlots.reverse wrote.live wrote'.live
      ((written_pc a).trans (written_pc b).symm) stack restore_safe
  rw [serial_partition]
  simp only [observe_append, execute_append]
  change observe entry s ++ observe (roundSequence 25 roundPlan) (execute entry s) ++
      observe reductionCode (execute (roundSequence 25 roundPlan) (execute entry s)) ++
      observe writeOutput (reducedState s) ++ observe restore (writtenState s) =
    observe entry t ++ observe (roundSequence 25 roundPlan) (execute entry t) ++
      observe reductionCode (execute (roundSequence 25 roundPlan) (execute entry t)) ++
      observe writeOutput (reducedState t) ++ observe restore (writtenState t)
  rw [trace_entry a b same, rounds_observe wins (a.entry ▸ init.pc) (b.entry ▸ init'.pc) rounds.live rounds'.live,
    reduction_observe rounds.pc rounds'.pc live live', trace_write a b same, after]

end Crypto.Kzg.FrMul.X86_64
