import Proofs.X25519Invert.X86Linked
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution
  move loadWord saveWord storeImmediate move_effect load_word_effect save_word_effect store_immediate_effect)

open Crypto.HMACSHA256.X86_64 (returnCode)

def entryBody : List Instr := [move .rbx .rdi,
  loadWord .rax .rsi 0 3, saveWord .rsp 0 .rax 4,
  loadWord .rax .rsi 8 4, saveWord .rsp 8 .rax 5,
  loadWord .rax .rsi 16 4, saveWord .rsp 16 .rax 5,
  loadWord .rax .rsi 24 4, saveWord .rsp 24 .rax 5,
  storeImmediate .rsp 32 1 9, storeImmediate .rsp 40 0 9, storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9,
  ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

def entry : List Instr := callerEnter 72 4 ++ entryBody

def finishBody : List Instr := [
  loadWord .rax .rsp 32 5, saveWord .rbx 0 .rax 3,
  loadWord .rax .rsp 40 5, saveWord .rbx 8 .rax 4,
  loadWord .rax .rsp 48 5, saveWord .rbx 16 .rax 4,
  loadWord .rax .rsp 56 5, saveWord .rbx 24 .rax 4]

def finish : List Instr := finishBody ++ returnCode 72 4

private def checkSequence (offset : Nat) (program : List Instr) : Bool :=
  match program with
  | [] => true
  | op :: rest => (decodeAt offset == some op) && checkSequence (offset + op.len) rest

set_option maxRecDepth 8192 in
theorem boundary_decodes : checkSequence 0 entry = true ∧ checkSequence 0xa5 finish = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem initialize_control (s : Cpu) (live : s.ms = none) :
    let out := execute entryBody s
    out.rip = s.rip + 79#64 ∧ out.regs.get .r12 = 254#64 ∧ out.regs.get .rbx = s.regs.get .rdi ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  simp (config := {decide := true}) [entryBody, execute, move_effect, load_word_effect, save_word_effect,
    store_immediate_effect, live, step_mov_reg_imm, Cpu.getReg, Value.writeView, Value.trunc,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem finish_control (s : Cpu) (live : s.ms = none) :
    let out := execute finishBody s
    out.rip = s.rip + 35#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  simp (config := {decide := true}) [finishBody, execute, load_word_effect, save_word_effect, live,
    Regs.get_set_ne, BitVec.add_assoc]

end Crypto.X25519.Invert.X86_64
