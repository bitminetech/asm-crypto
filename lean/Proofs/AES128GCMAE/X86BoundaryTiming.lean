import Proofs.AES128GCMAE.X86BoundaryReplay

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move move_effect immediate immediate_effect loadWord load_word_effect)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses returnCode)
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses caller_enter_public caller_return_public)
open Crypto.Reference (gcmRequired)

def headerEvents (pc input output : Val) : List Event :=
  staticEvents pc wrapperReadCode [[], [], [], [], [], [], [⟨false, input + 16#64, 8⟩], [⟨false, output, 8⟩]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3600000 in
private theorem header_trace (s : Cpu) (live : s.ms = none) :
    observations wrapperReadCode s = headerEvents s.rip (s.regs.get .rdx) (s.regs.get .r8) := by
  have mov (u : Cpu) (dst src : GPR) : ctrAccesses u (move dst src) = some [] := rfl
  have imm (u : Cpu) : ctrAccesses u (immediate .rax 1#64) = some [] := rfl
  have load (u : Cpu) (dst src : GPR) (off : Val) (len : Nat) :
      ctrAccesses u (loadWord dst src off len) = some [⟨false, u.regs.get src + off, 8⟩] := by
    change some [(⟨false, (fromReg src off).addr u (u.rip + BitVec.ofNat 64 len), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]
  simp only [headerEvents, wrapperReadCode, observations, mov, imm, load, Option.getD_some]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live), move_effect _ .r12 .rdx (by exact live),
    move_effect _ .r13 .rcx (by exact live), move_effect _ .r14 .r8 (by exact live),
    immediate_effect _ .rax 1#64 rfl (by exact live), load_word_effect _ .r15 .r12 16#64 5 (by exact live)]
  simp (config := {decide := true}) only [staticEvents, rangeAddresses, move, loadWord, immediate,
    List.zip_cons_cons, List.zip_nil_left, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.add_zero]

private theorem first_trace (s : Cpu) (live : s.ms = none) :
    observations firstGuard s = [(s.rip, subtractHeader, []), (s.rip + 4#64, checkCapacity, [])] := by
  have pc : (step subtractHeader s).rip = s.rip + 4#64 := by
    simp [subtractHeader, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg]
  change [(s.rip, subtractHeader, []), ((step subtractHeader s).rip, checkCapacity, [])] = _
  rw [pc]

private theorem last_trace (s : Cpu) (live : s.ms = none) :
    observations lastGuard s = [(s.rip, compareCount, []), (s.rip + 3#64, checkCount, [])] := by
  have pc : (step compareCount s).rip = s.rip + 3#64 := by
    simp [compareCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg]
  change [(s.rip, compareCount, []), ((step compareCount s).rip, checkCount, [])] = _
  rw [pc]

private theorem first_boundary {base : Val} (call : Invocation base) :
    (firstCheck call.cpu).ms = none ∧ (firstCheck call.cpu).rip =
      if (wrapperOutputCapacity call.cpu).toNat < 40 then wrapperPC base 0x202 else wrapperPC base 0x37 := by
  let s := wrapperRead call.cpu
  obtain ⟨entry, capacity, cursor⟩ := wrapper_entry_effect base call.cpu call.live call.pc (wrapper_header_read call)
  have canonicalBranch : canonical (s.rip + 0x1d5#64) = true := by rw [show s.rip = _ from cursor, wrapper_pc_plus]; exact exit_canonical call
  obtain ⟨pc, live⟩ := capacity_branch_effect s entry.live canonicalBranch
  refine ⟨live, ?_⟩
  change (step checkCapacity (step subtractHeader s)).rip = _
  rw [pc, show s.regs.get .rcx = _ from capacity, show s.rip = _ from cursor, wrapper_pc_plus, wrapper_pc_plus]

set_option maxRecDepth 10000 in
theorem entry_same_observations {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    guardEvents a.cpu = guardEvents b.cpu := by
  have originalPC := a.pc.trans b.pc.symm
  have originalSP := same.registers .rsp (by simp)
  have entered := caller_enter_public 824#64 7 originalPC originalSP a.live b.live
  have prepA := caller_enter_execution a.cpu 824#64 7 a.live
  have prepB := caller_enter_execution b.cpu 824#64 7 b.live
  obtain ⟨liveA, pcA, regsA, _⟩ := entered_caller_state a.cpu 824#64 7
  obtain ⟨liveB, pcB, regsB, _⟩ := entered_caller_state b.cpu 824#64 7
  have headers : observations wrapperReadCode (wrapperEnter a.cpu) = observations wrapperReadCode (wrapperEnter b.cpu) := by
    change observations wrapperReadCode (Crypto.ChaCha20.X86_64.execute (callerEnter 824#64 7) a.cpu) = _
    rw [prepA, show wrapperEnter b.cpu = _ from prepB, header_trace _ (liveA.trans a.live),
      header_trace _ (liveB.trans b.live), pcA, pcB, originalPC, regsA, regsB]
    simp (config := {decide := true}) only [Regs.get_set_ne, same.registers .rdx (by simp), same.registers .r8 (by simp)]
  obtain ⟨readA, _, guardA⟩ := wrapper_entry_effect base a.cpu a.live a.pc (wrapper_header_read a)
  obtain ⟨readB, _, guardB⟩ := wrapper_entry_effect base b.cpu b.live b.pc (wrapper_header_read b)
  obtain ⟨firstA, branchA⟩ := first_boundary a
  obtain ⟨firstB, branchB⟩ := first_boundary b
  have first : observations firstGuard (wrapperRead a.cpu) = observations firstGuard (wrapperRead b.cpu) := by
    rw [first_trace _ readA.live, first_trace _ readB.live, guardA, guardB]
  have last : observations lastGuard (firstCheck a.cpu) = observations lastGuard (firstCheck b.cpu) := by
    rw [last_trace _ firstA, last_trace _ firstB, branchA, branchB, same.capacity]
  unfold guardEvents
  rw [observations_append, observations_append, entered]
  change (_ ++ observations wrapperReadCode (wrapperEnter a.cpu)) ++ _ ++ _ =
    (_ ++ observations wrapperReadCode (wrapperEnter b.cpu)) ++ _ ++ _
  rw [headers, first, last, same.capacity]

set_option maxRecDepth 11000 in
theorem rejection_same_observations {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    rejectionEvents a.cpu = rejectionEvents b.cpu := by
  obtain ⟨aReady, aPc⟩ := wrapper_guard_effect base a.cpu a.live a.pc (wrapper_header_read a) (exit_canonical a)
  obtain ⟨bReady, bPc⟩ := wrapper_guard_effect base b.cpu b.live b.pc (wrapper_header_read b) (exit_canonical b)
  have shape : (wrapperGuard a.cpu).rip = (wrapperGuard b.cpu).rip := by
    rw [aPc, bPc, same.capacity, input_count a, input_count b, same.inputCount]
  have sp : (wrapperGuard a.cpu).regs.get .rsp = (wrapperGuard b.cpu).regs.get .rsp := by
    rw [aReady.stack, bReady.stack, wrapperStack, wrapperStack, Crypto.Poly1305.X86_64.callerStack,
      Crypto.Poly1305.X86_64.callerStack, same.registers .rsp (by simp)]
  rw [rejectionEvents, rejectionEvents, entry_same_observations same,
    caller_return_public 824#64 7 shape sp aReady.live bReady.live]

theorem rejection_scheduled_pair {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (envA : Environment a.scope) (envB : Environment b.scope)
    (short : (wrapperOutputCapacity a.cpu).toNat < gcmRequired a.plaintext) :
    ∃ outA outB, LinkedSchedule (family base) a.authority envA 0 a.cpu (rejectionEvents a.cpu) outA ∧
      LinkedSchedule (family base) b.authority envB 0 b.cpu (rejectionEvents a.cpu) outB := by
  have other : (wrapperOutputCapacity b.cpu).toNat < gcmRequired b.plaintext := by
    unfold gcmRequired at short ⊢
    rwa [← same.capacity, ← same.inputCount]
  have left := (reject_serial a short).1
  have right := (reject_serial b other).1
  obtain ⟨_, nativeA, _⟩ := left.scheduled envA a.permissions (images_protected a) 0 a.cpu.mem (fun _ _ => rfl)
  obtain ⟨_, nativeB, _⟩ := right.scheduled envB b.permissions (images_protected b) 0 b.cpu.mem (fun _ _ => rfl)
  rw [← rejection_same_observations same] at nativeB
  exact ⟨_, _, nativeA, nativeB⟩

end Crypto.AES128GCMAE.X86_64
