import Proofs.BlsMillerAdd.X86Frame
import Proofs.BlsG2Double.X86Trace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 1800000
namespace Crypto.BlsMillerAdd.X86_64

open Crypto.BlsG2Double.X86_64 (wrapperEvents)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state
  execute_append loadWord load_word_effect saveWord)
open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_enter_public caller_return_public)

private theorem observe_agrees (ops : List Instr) (s : Cpu)
    (shape : ∀ i ∈ ops, ∀ q, Crypto.P256.ModAdd.X86_64.dataAccesses q i = ctrAccesses q i) :
    wrapperEvents ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [wrapperEvents,observations,shape i List.mem_cons_self s,
      ih (step i s) (fun j h => shape j (List.mem_cons_of_mem _ h))]

private theorem capture_agrees (s : Cpu) : wrapperEvents capture s = observations capture s := by
  apply observe_agrees
  intro i h q
  have kind : i ∈ [⟨.push .q (.reg .rbx),1⟩,⟨.push .q (.reg .rbp),1⟩,⟨.push .q (.reg .r12),2⟩,
      ⟨.push .q (.reg .r13),2⟩,⟨.push .q (.reg .r14),2⟩,⟨.push .q (.reg .r15),2⟩,
      ⟨.bin .sub .q (.reg .rsp) (.imm 680#64),7⟩,
      Crypto.KzgBitReversal.X86_64.move .rbp .rdi,
        Crypto.KzgBitReversal.X86_64.move .r12 .rsi,
        Crypto.KzgBitReversal.X86_64.move .r13 .rdx,
        Crypto.KzgBitReversal.X86_64.move .rbx .rcx,
        Crypto.KzgBitReversal.X86_64.move .r14 .rsp] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem release_agrees (s : Cpu) : wrapperEvents release s = observations release s := by
  apply observe_agrees
  intro i h q
  have kind : i ∈ [zeroStatus,⟨.bin .add .q (.reg .rsp) (.imm 680#64),7⟩,popInstruction (.r15,2),
      popInstruction (.r14,2),popInstruction (.r13,2),popInstruction (.r12,2),
      popInstruction (.rbp,1),popInstruction (.rbx,1),⟨.ret,1⟩] := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem capture_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents capture s = wrapperEvents capture t := by
  rw [capture_agrees,capture_agrees,capture,Crypto.AES128CTR.X86_64.observations_append,
    Crypto.AES128CTR.X86_64.observations_append, caller_enter_public 680#64 7 pc sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have left := entered_caller_state s 680#64 7
  have right := entered_caller_state t 680#64 7
  have now : (enteredCaller s 680#64 7).rip = (enteredCaller t 680#64 7).rip := by rw [left.2.1,right.2.1,pc]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.KzgBitReversal.X86_64.move .rbp .rdi,
        Crypto.KzgBitReversal.X86_64.move .r12 .rsi,
        Crypto.KzgBitReversal.X86_64.move .r13 .rdx,
        Crypto.KzgBitReversal.X86_64.move .rbx .rcx,
        Crypto.KzgBitReversal.X86_64.move .r14 .rsp] q = [(q.rip,Crypto.KzgBitReversal.X86_64.move .rbp .rdi,[]),
         (q.rip+3#64,Crypto.KzgBitReversal.X86_64.move .r12 .rsi,[]),
         (q.rip+3#64+3#64,Crypto.KzgBitReversal.X86_64.move .r13 .rdx,[]),
         (q.rip+3#64+3#64+3#64,Crypto.KzgBitReversal.X86_64.move .rbx .rcx,[]),
         (q.rip+3#64+3#64+3#64+3#64,Crypto.KzgBitReversal.X86_64.move .r14 .rsp,[])] := by
    change observations [Crypto.Poly1305.X86_64.move .rbp .rdi,
        Crypto.Poly1305.X86_64.move .r12 .rsi,
        Crypto.Poly1305.X86_64.move .r13 .rdx,
        Crypto.Poly1305.X86_64.move .rbx .rcx,
        Crypto.Poly1305.X86_64.move .r14 .rsp] q = _
    simp only [observations,Crypto.Poly1305.X86_64.move_effect,live]
    rfl
  rw [moves _ (left.1.trans ls),moves _ (right.1.trans lt),now]

theorem release_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents release s = wrapperEvents release t := by
  rw [release_agrees, release_agrees]
  have rPC : (cleared s).rip = (cleared t).rip := congrArg (· + 2#64) pc
  have rSP : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simpa only [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using sp
  have rest := caller_return_public 680#64 7 rPC rSP
    (show (cleared s).ms = none from ls) (show (cleared t).ms = none from lt)
  change (s.rip, zeroStatus, []) :: observations (returnCode 680#64 7) (step zeroStatus s) =
    (t.rip, zeroStatus, []) :: observations (returnCode 680#64 7) (step zeroStatus t)
  rw [clear_effect _ ls, clear_effect _ lt, rest, pc]

#print axioms capture_public
#print axioms release_public

end Crypto.BlsMillerAdd.X86_64
