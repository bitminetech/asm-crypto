import Proofs.X25519MulStandard.X86Public

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (localAccesses operationChecked operation_checked loadWord saveWord)
open Crypto.X86_64 (linear)
open Crypto.X25519.MulA24.X86_64 (mov add adcHigh multiplyTop step_multiply_top)
open Crypto.X25519.Add.X86_64 (captureCarry restrictCarry foldLow)

def post : List Instr := scaledHigh ++ addLow ++ foldTop ++ foldLast ++ stores

def postForms : List Instr :=
  [⟨.mov .d (.reg .r11) (.imm 38), 6⟩,
   loadWord .rax .rsp 32 5, loadWord .rax .rsp 40 5, loadWord .rax .rsp 48 5, loadWord .rax .rsp 56 5,
   regMultiply, mov .r8 .rax, mov .r9 .rdx, mov .r9 .rax, mov .r10 .rdx, mov .r10 .rax,
   mov .rcx .rdx, mov .rcx .rax, add .rax .r9, add .rax .r10, add .rax .rcx, adcHigh,
   ⟨.bin .add .q (.reg .r8) (.mem (fromReg .rsp 0)), 4⟩,
   ⟨.bin .adc .q (.reg .r9) (.mem (fromReg .rsp 8)), 5⟩,
   ⟨.bin .adc .q (.reg .r10) (.mem (fromReg .rsp 16)), 5⟩,
   ⟨.bin .adc .q (.reg .rcx) (.mem (fromReg .rsp 24)), 5⟩,
   multiplyTop, foldLow, adcZero .r9, adcZero .r10, adcZero .rcx, captureCarry, restrictCarry,
   saveWord .rdi 0 .r8 3, saveWord .rdi 8 .r9 4, saveWord .rdi 16 .r10 4, saveWord .rdi 24 .rcx 4]

theorem post_covered : post.all (fun i => postForms.any (fun j => decide (i = j))) = true := by decide +kernel

structure PostPointers (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  target : t.regs.get .rdi = s.regs.get .rdi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem post_frame (s : Cpu) (i : Instr) (form : i ∈ postForms) (live : s.ms = none) :
    PostPointers s (step i s) := by
  simp only [postForms, List.mem_cons, List.not_mem_nil, or_false] at form
  repeat' rcases form with rfl | form
  all_goals
    first
    | (rw [step_reg_multiply _ live]; exact ⟨rfl,rfl⟩)
    | (rw [step_multiply_top _ live]; exact ⟨rfl,rfl⟩)
    | (rw [step_move _ _ _ live]; exact ⟨rfl,rfl⟩)
    | (rw [Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ live]; exact ⟨rfl,rfl⟩)
    | (rw [Crypto.Poly1305.X86_64.save_word_effect _ _ _ _ _ live]; exact ⟨rfl,rfl⟩)
    | (constructor <;>
        simp (config := {decide := true}) [add, adcHigh, adcZero, captureCarry, restrictCarry, foldLow,
          X86.step, X86.Live, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
          Cpu.writeOperand, Cpu.readOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setMdPair,
          Cpu.getReg, Cpu.undefBit, Regs.get_set_ne])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem post_addresses (s t : Cpu) (i : Instr) (form : i ∈ postForms) (same : PostPointers s t) :
    localAccesses s i = localAccesses t i := by
  simp only [postForms, List.mem_cons, List.not_mem_nil, or_false] at form
  repeat' rcases form with rfl | form
  all_goals first | rfl | simp [loadWord, saveWord, localAccesses, fromReg, Ea.addr, Ea.offset, same.stack, same.target,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option maxRecDepth 16384 in
theorem post_observe {s t : Cpu} (same : PostPointers s t) (pc : s.rip = t.rip)
    (liveS : (execute post s).ms = none) (liveT : (execute post t).ms = none) :
    publicEvents post s = publicEvents post t := by
  apply observe_pair PostPointers same pc liveS liveT
  · intro i hit
    have all : post.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
    have ok := List.all_eq_true.mp all i hit
    simp only [Bool.and_eq_true] at ok
    exact ⟨operation_checked ok.1, ok.2⟩
  · intro i hit a b beforeA beforeB inputs
    obtain ⟨j, jhit, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp post_covered i hit)
    have form : i ∈ postForms := (of_decide_eq_true eq).symm ▸ jhit
    have stepA := post_frame a i form beforeA
    have stepB := post_frame b i form beforeB
    exact ⟨post_addresses a b i form inputs, ⟨stepB.stack.trans (inputs.stack.trans stepA.stack.symm),
      stepB.target.trans (inputs.target.trans stepA.target.symm)⟩⟩

end Crypto.X25519.Mul.Standard.X86_64
