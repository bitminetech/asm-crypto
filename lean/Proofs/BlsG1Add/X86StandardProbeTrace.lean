import Proofs.BlsG1Add.X86StandardFrontTrace
import Proofs.BlsG1Add.X86StandardProbePlan

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6300000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.AES128CTR.X86_64 (observations caller_enter_public)

private theorem scan_public (comparison : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (left : s.regs.get .rcx = t.regs.get .rcx) (right : comparison = true → s.regs.get .rdx = t.regs.get .rdx)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (scanner comparison) s = wrapperEvents (scanner comparison) t := by
  have scan0 (a : Cpu) (live : a.ms = none) :
      wrapperEvents scanZero a =
        [(a.rip,scanZero[0]!,[⟨false,a.regs.get .rcx,8⟩]),(a.rip+3#64,scanZero[1]!,[])] := by
    simp only [scanZero,wrapperEvents,scan_or_memory _ live]
    simp [logicState,readAt,fromReg,
      Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]
  have scan1 (a : Cpu) (live : a.ms = none) :
      wrapperEvents scanCompare a =
        [(a.rip,scanCompare[0]!,[⟨false,a.regs.get .rcx,8⟩]),
         (a.rip+3#64,scanCompare[1]!,[⟨false,a.regs.get .rdx,8⟩]),
         (a.rip+6#64,scanCompare[2]!,[]),(a.rip+9#64,scanCompare[3]!,[]),
         (a.rip+13#64,scanCompare[4]!,[])] := by
    simp (disch := simp only [logicState,live]) only [scanCompare,wrapperEvents,scan_load,scan_xor,scan_or,lea_reg]
    simp [logicState,readAt,fromReg,
      Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,
      Regs.get_set_ne,BitVec.add_assoc]
  cases comparison
  · change wrapperEvents scanZero s = wrapperEvents scanZero t
    rw [scan0 _ ls,scan0 _ lt,pc,left]
  · change wrapperEvents scanCompare s = wrapperEvents scanCompare t
    rw [scan1 _ ls,scan1 _ lt,pc,left,right rfl]

theorem scan_repeat_public (comparison : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (left : s.regs.get .rcx = t.regs.get .rcx) (right : comparison = true → s.regs.get .rdx = t.regs.get .rdx)
    (ls : s.ms = none) (lt : t.ms = none) (n : Nat) :
    wrapperEvents (repeatScan comparison n) s = wrapperEvents (repeatScan comparison n) t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have a := scan_facts comparison s ls k
    have b := scan_facts comparison t lt k
    rw [repeatScan,wrapper_events_append,wrapper_events_append,ih,
      scan_public comparison (a.pc.trans ((congrArg (·+_) pc).trans b.pc.symm))
        (a.left.trans ((congrArg (·+_) left).trans b.left.symm))
        (fun h => a.right.trans ((congrArg (·+_) (right h)).trans b.right.symm)) a.live b.live]

private theorem setup_public (p : Probe) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents p.setup s = wrapperEvents p.setup t := by
  cases p <;> simp [Probe.setup,Probe.compare,Probe.leaLen,Probe.offset,Probe.ptr,Probe.offsets,wrapperEvents,
    lea_reg,ls,lt,pc,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

private theorem finish_public (p : Probe) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents p.finish s = wrapperEvents p.finish t := by
  have trace (a : Cpu) (live : a.ms = none) :
      wrapperEvents p.finish a =
        [(a.rip,p.finish[0]!,[]),(a.rip+3#64,p.finish[1]!,[]),(a.rip+9#64,p.finish[2]!,[])] := by
    let first : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
    let last : Instr := ⟨.cmov .e .q p.flag (.reg .r15),4⟩
    change [(a.rip,first,[]),((step first a).rip,setImmediate p.flag 0#64 6,[]),
      ((step (setImmediate p.flag 0#64 6) (step first a)).rip,last,[])] = _
    have test := step_test_reg_reg (len := 3) .q .rax .rax live
    have still : (step first a).ms = none := by
      change (step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ a).ms = none
      rw [test]
      exact live
    rw [set_immediate _ _ _ _ still]
    dsimp only [first]
    rw [test]
    simp only [BitVec.add_assoc]
    rfl
  rw [trace s ls,trace t lt,pc]

theorem probe_public (p : Probe) {s t : Cpu} (pc : s.rip = t.rip)
    (ptr : s.regs.get p.ptr = t.regs.get p.ptr) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents p.body s = wrapperEvents p.body t := by
  have a := setup_effect p s ls
  have b := setup_effect p t lt
  have apc := a.pc.trans ((congrArg (·+_) pc).trans b.pc.symm)
  have al := a.left.trans ((congrArg (·+_) ptr).trans b.left.symm)
  have ar (h : p.compare = true) := (a.right h).trans ((congrArg (·+_) ptr).trans (b.right h).symm)
  have sa := scan_facts p.compare _ a.live 6
  have sb := scan_facts p.compare _ b.live 6
  simp only [Probe.body,wrapper_events_append, execute_append]
  rw [setup_public p pc ls lt,scan_repeat_public p.compare apc al ar a.live b.live,
    finish_public p (sa.pc.trans ((congrArg (·+_) apc).trans sb.pc.symm)) sa.live sb.live]

theorem entry_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents selectorEnter s = wrapperEvents selectorEnter t := by
  have form (q : Cpu) : wrapperEvents (Crypto.Poly1305.X86_64.callerEnter 8#64 4) q =
      observations (Crypto.Poly1305.X86_64.callerEnter 8#64 4) q := by
    apply observe_agrees
    intro i h v
    have kind : i ∈ [⟨.push .q (.reg .rbx),1⟩,⟨.push .q (.reg .rbp),1⟩,⟨.push .q (.reg .r12),2⟩,
      ⟨.push .q (.reg .r13),2⟩,⟨.push .q (.reg .r14),2⟩,⟨.push .q (.reg .r15),2⟩,
      ⟨.bin .sub .q (.reg .rsp) (.imm 8#64),4⟩] := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  let tail := [move .rbx .rdi,move .rbp .rsi,⟨.lea .q .r12 (fromReg .rdx 576#64),7⟩,move .r13 .rdx,setImmediate .r15 1#64 6]
  have after (q : Cpu) (live : q.ms = none) :
      wrapperEvents tail q = [(q.rip,tail[0]!,[]),(q.rip+3#64,tail[1]!,[]),
        (q.rip+6#64,tail[2]!,[]),(q.rip+13#64,tail[3]!,[]),(q.rip+16#64,tail[4]!,[])] := by
    have empty (v : Cpu) (d r : GPR) : Crypto.P256.ModAdd.X86_64.dataAccesses v (move d r) = some [] := rfl
    have lea (v : Cpu) : Crypto.P256.ModAdd.X86_64.dataAccesses v ⟨.lea .q .r12 (fromReg .rdx 576#64),7⟩ =
        some [] := rfl
    simp (disch := exact live) only [tail,wrapperEvents,move_effect,lea_reg,empty,lea,Option.getD_some,BitVec.add_assoc]
    rfl
  change wrapperEvents (Crypto.Poly1305.X86_64.callerEnter 8#64 4 ++ tail) s =
    wrapperEvents (Crypto.Poly1305.X86_64.callerEnter 8#64 4 ++ tail) t
  rw [wrapper_events_append,wrapper_events_append,form,form,caller_enter_public 8#64 4 pc sp ls lt,
    Crypto.Poly1305.X86_64.caller_enter_execution _ _ _ ls,Crypto.Poly1305.X86_64.caller_enter_execution _ _ _ lt]
  have a := Crypto.Poly1305.X86_64.entered_caller_state s 8#64 4
  have b := Crypto.Poly1305.X86_64.entered_caller_state t 8#64 4
  rw [after _ (a.1.trans ls),after _ (b.1.trans lt),a.2.1,b.2.1,pc]

end Crypto.BlsG1Add.Standard.X86_64
