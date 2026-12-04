import Models.X25519LadderImage
import Proofs.Ed25519Freeze.X86Arithmetic
import Proofs.Ed25519Freeze.RISCV64Arithmetic
import Proofs.Poly1305.RISCV64Init

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X25519.Add.X86_64 (resultWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Ed25519.Freeze (reduceWords)
open Crypto.Ed25519.Freeze.X86_64 (fold addOffset select fold_effect addOffset_effect select_effect)

def reduction : List Instr := fold ++ fold ++ addOffset ++ select

theorem reduction_decodes :
    ((instructions.drop 159).take 29).mapM Crypto.Ed25519.Freeze.X86_64.decodeChunk = some reduction := by
  decide +kernel

attribute [local irreducible] execute

theorem reduction_effect (s : Cpu) (live : s.ms = none) :
    let out := execute reduction s
    resultWords out = reduceWords (resultWords s) ∧
      out.ms = none ∧ out.mem = s.mem ∧
      out.regs.get .rsp = s.regs.get .rsp := by
  let first := execute fold s
  let second := execute fold first
  let offset := execute addOffset second
  obtain ⟨one, _, sp1, mem1, live1, _⟩ := fold_effect s live
  obtain ⟨two, _, sp2, mem2, live2, _⟩ := fold_effect first live1
  obtain ⟨moved, retained, _, sp3, mem3, live3, _⟩ := addOffset_effect second live2
  obtain ⟨chosen, _, sp4, mem4, live4, _⟩ := select_effect offset live3
  simp only [reduction, List.append_assoc, execute_append]
  refine ⟨?_, live4, mem4.trans (mem3.trans (mem2.trans mem1)), sp4.trans (sp3.trans (sp2.trans sp1))⟩
  rw [chosen, moved, retained, two, one, reduceWords]

end Crypto.X25519.Ladder.X86_64

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.Ed25519.Freeze (reduceWords)
open Crypto.Ed25519.Freeze.RISCV64 (fold addOffset select fold_effect addOffset_effect select_effect outputWords)

def reduction : List Op := fold ++ fold ++ addOffset ++ select

theorem reduction_decodes :
    ((instructions.drop 168).take 47).mapM decodeChunk = some reduction := by decide +kernel

attribute [local irreducible] execute

theorem reduction_effect (s : CPU) : outputWords (execute reduction s) = reduceWords (outputWords s) := by
  simp only [reduction, List.append_assoc, execute_append]
  rw [select_effect, (addOffset_effect _).1, (addOffset_effect _).2, fold_effect, fold_effect, reduceWords]

end Crypto.X25519.Ladder.RISCV64
