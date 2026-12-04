import Proofs.Ed25519Freeze.X86Arithmetic
import Proofs.X25519Add.X86Serial

namespace Crypto.Ed25519.Freeze.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Add.X86_64 (loads stores resultWords memoryWords read_loads stores_effect storeWords)
open Crypto.X86_64 (byteView)

def body : List Instr := loads ++ fold ++ fold ++ addOffset ++ select ++ stores

private theorem execute_append (front back : List Instr) (s : Cpu) :
    execute (front ++ back) s = execute back (execute front s) := by
  simp [execute, List.foldl_append]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem body_serial (s : Cpu) (live : s.ms = none) :
    let input := memoryWords s (s.regs.get .rsi)
    let answer := reduceWords input
    let out := execute body s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rdi) answer ∧
      out.ms = none ∧ Canonical input.bytes answer.bytes := by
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
  have answer : resultWords chosen = reduceWords (memoryWords s (s.regs.get .rsi)) := by
    rw [selected, changed, retained, two, one, initial, reduceWords]
  simp only [body, List.append_assoc, execute_append]
  change byteView (execute stores chosen).mem = _ ∧ _ ∧ _
  refine ⟨?_, live₅, canonical_words _⟩
  rw [written, mem₄, mem₃, mem₂, mem₁, mem₀, out₄, out₃, out₂, out₁, out₀, answer]

end Crypto.Ed25519.Freeze.X86_64
