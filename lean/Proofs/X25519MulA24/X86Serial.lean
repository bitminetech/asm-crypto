import Proofs.X25519MulA24.X86Arithmetic
import Proofs.X25519Add.X86Serial

namespace Crypto.X25519.MulA24.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (byteView)
open Crypto.X25519.Add (Words Words.bytes mask38 addLastCarry38)
open Crypto.X25519.Add.X86_64 (captureCarry restrictCarry capture_mask foldLow foldWords stores
  memoryWords resultWords storeWords stores_effect last_fold_effect)

def body : List Instr :=
  scale ++ [multiplyTop] ++ foldWords ++ [captureCarry, restrictCarry, foldLow] ++ stores

theorem program_body : program = body ++ [returnInstr] := by
  simp only [body, program, List.append_assoc]

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem body_serial (s : Cpu) (live : s.ms = none) :
    let a := memoryWords s (s.regs.get .rsi)
    let answer := result a
    let out := execute body s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rdi) answer ∧
      out.ms = none ∧ RepresentsScale a.bytes answer.bytes := by
  let wide := execute scale s
  let folded := execute (multiplyTop :: foldWords) wide
  let last := execute [captureCarry, restrictCarry] folded
  let reduced := execute [foldLow] last
  let a := memoryWords s (s.regs.get .rsi)
  obtain ⟨scaled, dest1, _, mem1, live1⟩ := scale_effect s live
  obtain ⟨foldedEq, dest2, _, mem2, live2⟩ := first_fold_effect wide live1
  obtain ⟨carry, dest3, keep8, keep9, keep10, keep11, mem3, live3, _⟩ := capture_mask folded live2
  have carryReady : last.regs.get .rax = mask38 folded.flags.cf := carry
  obtain ⟨lastEq, dest4, mem4, live4, _⟩ := last_fold_effect last live3 folded.flags.cf carryReady
  obtain ⟨stored, _, live5, _⟩ := stores_effect reduced live4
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
  have dest : reduced.regs.get .rdi = s.regs.get .rdi :=
    dest4.trans (dest3.trans (dest2.trans dest1))
  have mem : reduced.mem = s.mem := mem4.trans (mem3.trans (mem2.trans mem1))
  have sequence : execute body s = execute stores reduced := by
    simp only [body, execute_append, last, reduced, folded, wide, List.append_assoc]
    rfl
  dsimp only
  rw [sequence]
  refine ⟨?_, live5, result_reference a⟩
  exact stored.trans (by rw [dest, mem, exactWords])

end Crypto.X25519.MulA24.X86_64
