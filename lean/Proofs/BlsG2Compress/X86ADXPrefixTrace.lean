import Proofs.BlsG2Compress.X86ADXPrefix
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state execute_append)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_enter_public)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)
open Crypto.BlsFp2SignBit.X86_64.ADX (fold_effect reduceOne)

theorem observe_agrees (ops : List Instr) (s : Cpu)
    (shape : ∀ i ∈ ops, ∀ q, Crypto.P256.ModAdd.X86_64.dataAccesses q i = ctrAccesses q i) :
    wrapperEvents ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [wrapperEvents, observations, shape i List.mem_cons_self s,
      ih (step i s) (fun j h => shape j (List.mem_cons_of_mem _ h))]

private theorem capture_agrees (s : Cpu) : wrapperEvents capture s = observations capture s := by
  apply observe_agrees
  intro i h q
  have kind : i ∈ [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩,
      ⟨.push .q (.reg .r13), 2⟩, ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
      ⟨.bin .sub .q (.reg .rsp) (.imm 216#64), 7⟩,
      Crypto.Poly1305.X86_64.move .rbx .rdi, Crypto.Poly1305.X86_64.move .rbp .rsi] := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem capture_public {s t : Cpu} (samePC : s.rip = t.rip) (sameSP : stack s = stack t)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents capture s = wrapperEvents capture t := by
  rw [capture_agrees, capture_agrees, capture, Crypto.AES128CTR.X86_64.observations_append,
    Crypto.AES128CTR.X86_64.observations_append, caller_enter_public 216#64 7 samePC sameSP ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have left := entered_caller_state s 216#64 7
  have right := entered_caller_state t 216#64 7
  have now : (enteredCaller s 216#64 7).rip = (enteredCaller t 216#64 7).rip := by rw [left.2.1, right.2.1, samePC]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.Poly1305.X86_64.move .rbx .rdi, Crypto.Poly1305.X86_64.move .rbp .rsi] q =
        [(q.rip, Crypto.Poly1305.X86_64.move .rbx .rdi, []),
          (q.rip+3#64, Crypto.Poly1305.X86_64.move .rbp .rsi, [])] := by
    simp only [observations, Crypto.Poly1305.X86_64.move_effect _ _ _ live]
    rfl
  rw [moves _ (left.1.trans ls), moves _ (right.1.trans lt), now]

private theorem word_events (s : Cpu) (live : s.ms = none) : wrapperEvents foldWord s =
    [(s.rip, foldWord[0]!, [⟨false, s.regs.get .rcx, 8⟩]), (s.rip+3#64, foldWord[1]!, [])] := by
  simp [wrapperEvents, foldWord, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩ s).rip = s.rip+3#64
  rw [step_or_reg_op (s := s) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live s from live) rfl]

private theorem words_public (n : Nat) {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (List.replicate n foldWord).flatten s = wrapperEvents (List.replicate n foldWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, wrapper_events_append, word_events _ ls, word_events _ lt, pc, address]
    have folded (s : Cpu) (live : s.ms = none) : execute foldWord s = {s with
        regs := (s.regs.set .rax (reduceOne s)).set .rcx (s.regs.get .rcx + 8#64)
        flags := Flags.logic .q (reduceOne s) (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}
        rip := s.rip+7#64 } := fold_effect s live
    rw [ih (s := execute foldWord s) (t := execute foldWord t)
      (by rw [folded _ ls, folded _ lt, pc])
      (by rw [folded _ ls, folded _ lt, Regs.get_set_same, Regs.get_set_same, address])
      (by rw [folded _ ls]; exact ls) (by rw [folded _ lt]; exact lt)]

private theorem scan_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rbx = t.regs.get .rbx)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents scan s = wrapperEvents scan t := by
  have start (q : Cpu) (live : q.ms = none) : wrapperEvents scanInit q =
      [(q.rip, scanInit[0]!, []), (q.rip+7#64, scanInit[1]!, [])] := by
    simp [wrapperEvents, scanInit, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip, fromReg, Ea.lock]
  rw [scan, wrapper_events_append, wrapper_events_append, start _ ls, start _ lt, pc]
  rw [words_public 12 (s := execute scanInit s) (t := execute scanInit t)
    (by rw [start_scan _ ls, start_scan _ lt, pc])
    (by rw [start_scan _ ls, start_scan _ lt]; simp [Regs.get_set_ne, Regs.get_set_same, address])
    (by rw [start_scan _ ls]; exact ls) (by rw [start_scan _ lt]; exact lt)]

set_option maxRecDepth 15000 in
private theorem mark_events (s : Cpu) (live : s.ms = none) : wrapperEvents mark s =
    [(s.rip, mark[0]!, []), (s.rip+3#64, mark[1]!, []), (s.rip+9#64, mark[2]!, []), (s.rip+14#64, mark[3]!, [])] := by
  simp (config := {decide := true}) [mark, wrapperEvents, Crypto.P256.ModAdd.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step_test_reg_reg, step_mov_reg_imm, Live, live,
    Cpu.undefBit, Oracle.draw, BitVec.add_assoc, Cpu.setReg, Cpu.setRip, Cpu.setFlags]

structure SamePublic (a b : Cpu) : Prop where
  stack : stack a = stack b
  input : (input a).base = (input b).base
  output : (output a).base = (output b).base
  returnAddress : a.mem.readSize .q (Crypto.BlsG2Compress.X86_64.ADX.stack a) = b.mem.readSize .q (Crypto.BlsG2Compress.X86_64.ADX.stack b)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3500000 in
theorem head_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    wrapperEvents head a.cpu = wrapperEvents head b.cpu := by
  have pc := a.atEntry.trans b.atEntry.symm
  have left := capture_effect a.cpu a.live
  have right := capture_effect b.cpu b.live
  have foldA := scan_effect (captured a.cpu) left.live
  have foldB := scan_effect (captured b.cpu) right.live
  have capturePC : (captured a.cpu).rip = (captured b.cpu).rip := by rw [left.pc, right.pc, pc]
  have scanPC : (scanned (captured a.cpu)).rip = (scanned (captured b.cpu)).rip := by rw [foldA.pc, foldB.pc, capturePC]
  simp only [head, wrapper_events_append, capture_public pc same.stack a.live b.live]
  change _ ++ wrapperEvents scan (captured a.cpu) ++ wrapperEvents mark (scanned (captured a.cpu)) =
    _ ++ wrapperEvents scan (captured b.cpu) ++ wrapperEvents mark (scanned (captured b.cpu))
  rw [scan_public capturePC (left.input.trans (same.input.trans right.input.symm)) left.live right.live,
    mark_events _ foldA.live, mark_events _ foldB.live, scanPC]

theorem args_public (child : Callee) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents child.arguments s = wrapperEvents child.arguments t := by
  cases child <;> simp (config := {decide := true}) [wrapperEvents, Callee.arguments, Crypto.BlsFp2Neg.X86_64.lea_reg,
    Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, ls, lt, pc]

end Crypto.BlsG2Compress.X86_64.ADX
