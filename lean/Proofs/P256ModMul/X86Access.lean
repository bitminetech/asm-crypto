import Proofs.P256ModMul.X86Replay
import Proofs.P256ModMul.X86Serial
import Proofs.KzgFrMul.X86Access

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase returnSlots run_save_registers)
open Crypto.Kzg.FrMul.X86_64 (AddressWindow BodyRights DataPermitted bodyChecked body_grants body_observes
  push_grants push_observe restore_grants restore_observe walk_pc codeSpan
  instructionAllowed)

def body : List Instr := roundSequence slots ++ (subtract ++ select) ++ stores

theorem code_sections : code = (entry ++ body) ++ restore := by
  rw [partitions]
  simp only [body, List.append_assoc]

def windows : List AddressWindow :=
  [⟨.rsi, false, 32⟩, ⟨.rbx, false, 32⟩, ⟨.rcx, false, 40⟩, ⟨.rdi, true, 32⟩]

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

theorem body_state (s : Cpu) : execute body (execute entry s) = writtenState s := by
  simp only [body, execute_append, writtenState, reducedState]

private theorem body_linear : body.all (fun i => instructionAllowed i.op && Crypto.X86_64.linear i) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 17000000 in
private theorem body_checked : bodyChecked windows false 28 body = true := by decide +kernel

set_option maxRecDepth 24000 in
private theorem written_pc {s : Cpu} {base : Val} (atEntry : s.rip = base) (live : (writtenState s).ms = none) :
    (writtenState s).rip = base + 945#64 := by
  rw [← body_state, walk_pc _ _ body_linear (body_state s ▸ live), (entry_effect s (by
    have h : (execute body (execute entry s)).ms = none := body_state s ▸ live
    exact Crypto.Poly1305.X86_64.execute_live_before (entry ++ body) s (by
      simpa only [execute_append] using h))).pc, atEntry, BitVec.add_assoc]
  rfl

structure CallGrants (a : Authority) (s : Cpu) : Prop where
  left : ∀ off width, off + width ≤ 32 → DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, width⟩
  right : ∀ off width, off + width ≤ 32 → DataPermitted a ⟨false, s.regs.get .rdx + BitVec.ofNat 64 off, width⟩
  table : ∀ off width, off + width ≤ 40 → DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 off, width⟩
  result : ∀ off width, off + width ≤ 32 → DataPermitted a ⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, width⟩
  scratchRead : ∀ off, off + 8 ≤ 48 → DataPermitted a ⟨false, savedBase s + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 48 → DataPermitted a ⟨true, savedBase s + BitVec.ofNat 64 off, 8⟩
  link : DataPermitted a ⟨false, s.regs.get .rsp, 8⟩

private theorem pushes (s : Cpu) (live : s.ms = none) :
    execute pushCode s = saveSlots.foldl Crypto.HMACSHA256.X86_64.saveRegister s :=
  run_save_registers saveSlots s live

private theorem after_push (s : Cpu) (live : s.ms = none) :
    (execute pushCode s).ms = none ∧ (execute pushCode s).rip = s.rip + 10#64 := by
  rw [pushes s live]
  simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, live, BitVec.add_assoc]

private theorem entry_grants {s : Cpu} {base : Val} {a : Authority} (atEntry : s.rip = base)
    (live : s.ms = none) (grants : CallGrants a s) : DataGrants a entry s := by
  rw [entry_shape, data_grants_append]
  obtain ⟨active, pos⟩ := after_push s live
  refine ⟨?_, body_grants (ws := []) (pool := false) (off := 10) (by decide +kernel)
    ⟨by simp, by simp⟩ (atEntry ▸ pos) (setup_effect _ active).live⟩
  exact push_grants saveSlots (savedBase s) s live (by simp [savedBase, saveSlots, BitVec.sub_add_cancel])
    grants.scratchWrite

private theorem safe_pops : ∀ slot ∈ returnSlots, slot.1 ≠ .rsp := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5500000 in
theorem call_grants {s : Cpu} {base : Val} {a : Authority} (atEntry : s.rip = base)
    (inputs : InputValues s) (allowed : CallGrants a s) : DataGrants a code s := by
  have init := entry_effect s inputs.live
  obtain ⟨_, _, stack, active, _⟩ := computed_output s inputs
  have bodyRights : BodyRights a base windows false (execute entry s) := by
    refine ⟨?_, by simp⟩
    intro w member off width fits
    simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa only [init.input] using allowed.left off width fits
    · simpa only [init.pair] using allowed.right off width fits
    · simpa only [init.table] using allowed.table off width fits
    · simpa only [init.output] using allowed.result off width fits
  have callBody : DataGrants a body (execute entry s) :=
    body_grants body_checked bodyRights (atEntry ▸ init.pc) (body_state s ▸ active)
  rw [code_sections, data_grants_append, data_grants_append, execute_append, body_state]
  refine ⟨⟨entry_grants atEntry inputs.live allowed, callBody⟩, ?_⟩
  apply restore_grants returnSlots (savedBase s) 0 (writtenState s) active
    (by simpa only [savedBase, BitVec.add_zero] using stack) safe_pops (by decide)
  intro off _ alignment extent
  by_cases privateSlot : off + 8 ≤ 48
  · exact allowed.scratchRead off privateSlot
  · have layout : off = 48 := by change off + 8 ≤ 56 at extent; omega
    rw [layout, show savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp from BitVec.sub_add_cancel ..]
    exact allowed.link

structure PublicPointers (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  result : s.regs.get .rdi = t.regs.get .rdi
  left : s.regs.get .rsi = t.regs.get .rsi
  right : s.regs.get .rdx = t.regs.get .rdx
  table : s.regs.get .rcx = t.regs.get .rcx

private theorem trace_entry {s t : Cpu} {base : Val} (pc : s.rip = base) (pc' : t.rip = base)
    (live : s.ms = none) (live' : t.ms = none) (same : PublicPointers s t) : observe entry s = observe entry t := by
  rw [entry_shape, observe_append, observe_append]
  have pre : observe pushCode s = observe pushCode t :=
    push_observe saveSlots live live' (pc.trans pc'.symm) same.stack
  obtain ⟨liveA, pcA⟩ := after_push s live
  obtain ⟨liveB, pcB⟩ := after_push t live'
  have tail : observe setup (execute pushCode s) = observe setup (execute pushCode t) :=
    body_observes (ws := []) (pool := false) (off := 10) (by decide +kernel) (by simp)
      (pc ▸ pcA) (pc' ▸ pcB) (setup_effect _ liveA).live (setup_effect _ liveB).live
  exact congrArg₂ List.append pre tail

theorem public_trace {s t : Cpu} {base : Val} (pc : s.rip = base) (pc' : t.rip = base)
    (a : InputValues s) (b : InputValues t) (same : PublicPointers s t) :
    observe code s = observe code t := by
  have sa := entry_effect s a.live
  have tb := entry_effect t b.live
  obtain ⟨_, _, stack, live, _⟩ := computed_output s a
  obtain ⟨_, _, stack', live', _⟩ := computed_output t b
  have addresses : ∀ w ∈ windows, (execute entry s).regs.get w.reg = (execute entry t).regs.get w.reg := by
    intro w member
    simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [sa.input, tb.input, same.left]
    · rw [sa.pair, tb.pair, same.right]
    · rw [sa.table, tb.table, same.table]
    · rw [sa.output, tb.output, same.result]
  have data : observe body (execute entry s) = observe body (execute entry t) :=
    body_observes (pool := false) body_checked addresses
    (pc ▸ sa.pc) (pc' ▸ tb.pc) (body_state s ▸ live) (body_state t ▸ live')
  have sp : (writtenState s).regs.get .rsp = (writtenState t).regs.get .rsp := by
    rw [stack, stack', same.stack]
  have back : observe restore (writtenState s) = observe restore (writtenState t) :=
    restore_observe returnSlots live live' ((written_pc pc live).trans (written_pc pc' live').symm) sp safe_pops
  simp only [code_sections, observe_append, execute_append, body_state]
  exact congrArg₂ List.append (congrArg₂ List.append (trace_entry pc pc' a.live b.live same) data) back

end Crypto.P256.ModMul.X86_64
