import Proofs.Ed25519Freeze.X86Arithmetic
import Proofs.X25519Add.X86Serial

namespace Crypto.Ed25519.Freeze.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Add.X86_64 (resultWords memoryWords storeWords)
open Crypto.X86_64 (byteView)

open Crypto.Poly1305.X86_64 (load_word_effect saveWord step_mov)
open Crypto.X86_64 (byteView_write64)

theorem read_loads (s : Cpu) (live : s.ms = none) :
    let out := execute loads s
    resultWords out = memoryWords s (s.regs.get .rdi) ∧
    out.regs.get .rdx = s.regs.get .rdx ∧ out.regs.get .rsi = s.regs.get .rsi ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [execute, loads, load_word_effect, live, Cpu.setRip,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, resultWords, memoryWords]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rsi) (resultWords s) ∧
      out.regs = s.regs ∧ out.ms = none ∧ out.rip = s.rip + 15#64 := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, BitVec.add_assoc, storeWords, resultWords, byteView_write64]

set_option maxHeartbeats 4000000 in
theorem zero_effect (s : Cpu) (live : s.ms = none) :
    (execute [zeroStatus] s).mem = s.mem ∧ (execute [zeroStatus] s).ms = none ∧
    (execute [zeroStatus] s).regs.get .rax = 0 := by
  have clear : step zeroStatus s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
    rw [zeroStatus, step_xor_reg_reg _ _ _ live]
    simp [Value.trunc, Value.writeView, Size.mask]
  simp [execute, clear, Regs.get_set_same, live]

def body : List Instr := loads ++ fold ++ fold ++ addOffset ++ select ++ stores ++ [zeroStatus]

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem body_serial (s : Cpu) (live : s.ms = none) :
    let input := memoryWords s (s.regs.get .rdi)
    let answer := reduceWords input
    let out := execute body s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rsi) answer ∧
      out.ms = none ∧ out.regs.get .rax = 0 ∧ Canonical input.bytes answer.bytes := by
  let loaded := execute loads s
  let first := execute fold loaded
  let second := execute fold first
  let offset := execute addOffset second
  let chosen := execute select offset
  obtain ⟨initial, _, out₀, mem₀, live₀, _⟩ := read_loads s live
  obtain ⟨one, out₁, _, mem₁, live₁, _⟩ := fold_effect loaded live₀
  obtain ⟨two, out₂, _, mem₂, live₂, _⟩ := fold_effect first live₁
  obtain ⟨changed, retained, out₃, _, mem₃, live₃, _⟩ := addOffset_effect second live₂
  obtain ⟨selected, out₄, _, mem₄, live₄, _⟩ := select_effect offset live₃
  obtain ⟨written, _, live₅, _⟩ := stores_effect chosen live₄
  have answer : resultWords chosen = reduceWords (memoryWords s (s.regs.get .rdi)) := by
    rw [selected, changed, retained, two, one, initial, reduceWords]
  simp only [body, List.append_assoc, execute_append]
  change byteView (execute [zeroStatus] (execute stores chosen)).mem = _ ∧ _
  obtain ⟨zeroMem, zeroLive, zeroReg⟩ := zero_effect (execute stores chosen) live₅
  rw [zeroMem]
  refine ⟨?_, zeroLive, zeroReg, canonical_words _⟩
  rw [written, mem₄, mem₃, mem₂, mem₁, mem₀, out₄, out₃, out₂, out₁, out₀, answer]

end Crypto.Ed25519.Freeze.X86_64
