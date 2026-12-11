import Proofs.X25519MulA24.X86Arithmetic
import Proofs.X25519Add.X86Serial
import Proofs.Ed25519Sub.X86Serial

namespace Crypto.X25519.MulA24.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Poly1305.X86_64 (saveWord step_mov)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X25519.Add (Words Words.bytes mask38 addLastCarry38)
open Crypto.X25519.Add.X86_64 (captureCarry restrictCarry capture_mask foldLow foldWords
  memoryWords resultWords storeWords last_fold_effect)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rsi) (resultWords s) ∧
      out.ms = none := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, BitVec.add_assoc, storeWords, resultWords, byteView_write64]

def body : List Instr :=
  scale ++ [multiplyTop] ++ foldWords ++ [captureCarry, restrictCarry, foldLow] ++ stores ++ [zeroStatus]

theorem program_body : program = body ++ [returnInstr] := by
  simp only [body, program, List.append_assoc, List.cons_append, List.nil_append]

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

private def afterSbb (s : Cpu) : Cpu :=
  let a := s.regs.get .rax
  let flags := Flags.sbb .q a a s.flags.cf s.flags
  ((s.setFlags flags).setReg .q .rax (Flags.sbbResult .q a a s.flags.cf)).setRip (s.rip + 3#64)

private theorem step_sbb (s : Cpu) (live : s.ms = none) :
    step captureCarry s = afterSbb s := by
  have lock : (Op.bin .sbb .q (.reg .rax) (.reg .rax)).lockIllegal = false := by decide
  have operands : wellFormed2 (.reg .rax) (.reg .rax) = true := by decide
  simp only [captureCarry, afterSbb, step, Cpu.stopped, live, Option.isSome_none,
    lock, operands, Bool.not_true, Bool.false_eq_true, if_false]
  simp [Cpu.readOperand, Cpu.getReg, Cpu.writeOperand]

private def afterAnd (s : Cpu) : Cpu :=
  let value := Value.trunc .d (Value.trunc .d (s.regs.get .rax) &&& 38#64)
  let (af, after) := s.undefBit
  ((after.setFlags (Flags.logic .d value af s.flags)).setReg .d .rax value).setRip (s.rip + 3#64)

private theorem step_and_mask (s : Cpu) (live : s.ms = none) :
    step restrictCarry s = afterAnd s := by
  simp only [restrictCarry, afterAnd, step, Cpu.stopped, live, Option.isSome_none,
    Bool.false_eq_true, if_false]
  rfl

private theorem mask_preserves_result (s : Cpu) (live : s.ms = none) :
    (execute [captureCarry, restrictCarry] s).regs.get .rsi = s.regs.get .rsi := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  have midLive : (afterSbb s).ms = none := live
  rw [step_sbb s live, step_and_mask (afterSbb s) midLive]
  simp (config := {decide := true}) [afterSbb, afterAnd, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
    Cpu.setReg, Regs.get_set_ne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem body_serial (s : Cpu) (live : s.ms = none) :
    let a := memoryWords s (s.regs.get .rdi)
    let answer := result a
    let out := execute body s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rsi) answer ∧
      out.ms = none ∧ out.regs.get .rax = 0 ∧ RepresentsScale a.bytes answer.bytes := by
  let wide := execute scale s
  let folded := execute (multiplyTop :: foldWords) wide
  let last := execute [captureCarry, restrictCarry] folded
  let reduced := execute [foldLow] last
  let a := memoryWords s (s.regs.get .rdi)
  obtain ⟨scaled, dest1, _, mem1, live1⟩ := scale_effect s live
  obtain ⟨foldedEq, dest2, _, mem2, live2⟩ := first_fold_effect wide live1
  obtain ⟨carry, _, keep8, keep9, keep10, keep11, mem3, live3, _⟩ := capture_mask folded live2
  have carryReady : last.regs.get .rax = mask38 folded.flags.cf := carry
  obtain ⟨lastEq, _, mem4, live4, _⟩ := last_fold_effect last live3 folded.flags.cf carryReady
  obtain ⟨stored, live5⟩ := stores_effect reduced live4
  have keptWords : resultWords last = resultWords folded := by
    change last.regs.get .r8 = folded.regs.get .r8 at keep8
    change last.regs.get .r9 = folded.regs.get .r9 at keep9
    change last.regs.get .r10 = folded.regs.get .r10 at keep10
    change last.regs.get .r11 = folded.regs.get .r11 at keep11
    simp only [resultWords, keep8, keep9, keep10, keep11]
  have observed : (resultWords folded, folded.flags.cf) = reduceWide (scaleLimbs a) :=
    foldedEq.trans (congrArg reduceWide scaled)
  have exactWords : resultWords reduced = result a :=
    lastEq.trans (congrArg addLastCarry38
      ((congrArg (fun w => (w, folded.flags.cf)) keptWords).trans observed))
  have dest3 := mask_preserves_result folded live2
  have dest4 : reduced.regs.get .rsi = last.regs.get .rsi := by
    change (step foldLow last).regs.get .rsi = last.regs.get .rsi
    unfold foldLow
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live3 (by decide)]
    simp [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne]
    rfl
  have dest : reduced.regs.get .rsi = s.regs.get .rsi :=
    dest4.trans (dest3.trans (dest2.trans dest1))
  have mem : reduced.mem = s.mem := mem4.trans (mem3.trans (mem2.trans mem1))
  have sequence : execute body s = execute (stores ++ [zeroStatus]) reduced := by
    simp only [body, execute_append, last, reduced, folded, wide, List.append_assoc]
    rfl
  dsimp only
  rw [sequence]
  rw [execute_append]
  obtain ⟨ok, unchanged, live6⟩ := Crypto.Ed25519.Sub.X86_64.status_effect (execute stores reduced) live5
  refine ⟨?_, live6, ok, result_reference a⟩
  exact (congrArg byteView unchanged).trans (stored.trans (by rw [dest, mem, exactWords]))

end Crypto.X25519.MulA24.X86_64
