import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayFinish
import Proofs.Poly1305.X86BlockTail

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open Blocks (Context Passed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def withStrides (s : Cpu) := execute strides s
def withPoints (s : Cpu) := execute points (withStrides s)
def withScalars (s : Cpu) := execute scalars (withPoints s)
def cpu (s : Cpu) := execute ops s
def events (s : Cpu) := rangeEvents ops s

theorem cpu_eq (s : Cpu) : cpu s = execute finish (withScalars s) := by
  simp only [cpu,ops,withScalars,withPoints,withStrides,execute_append]

structure Start (c : Context) (l : Layout) (v : Input) (s t : Cpu) : Prop where
  passed : Passed c l v s t
  grants : Crypto.Kzg.CellChallenge.X86_64.Ready c.auth t ops

variable {c : Context} {l : Layout} {v : Input} {u s t : Cpu}

theorem Start.sizes (h : Start c l v u s) :
    Keep s (withStrides s) ∧ (withStrides s).mem = s.mem ∧ (withStrides s).rip = s.rip + 12#64 ∧
    (withStrides s).regs.get .rax = s.regs.get .r15 + 278528#64 ∧
    (withStrides s).regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 112#64) := by
  exact strides_effect s h.passed.kept.live

theorem Start.firstLive (h : Start c l v u s) : (withStrides s).ms = none :=
  h.sizes.1.2.2.2.2.2.2.2.trans h.passed.kept.live

theorem Start.points (h : Start c l v u s) :
    Keep (withStrides s) (withPoints s) ∧ (withPoints s).mem = pointMemory (withStrides s) ∧ (withPoints s).rip = (withStrides s).rip + 45#64 ∧
    (withPoints s).regs.get .rcx = (withStrides s).regs.get .rcx ∧
    (withPoints s).regs.get .rax = (withStrides s).regs.get .rax + ((withStrides s).regs.get .rcx * 8#64) + ((withStrides s).regs.get .rcx * 8#64) + ((withStrides s).regs.get .rcx * 144#64) + ((withStrides s).regs.get .rcx * 144#64) := by
  exact points_effect (withStrides s) (h.sizes.1.2.2.2.2.2.2.2.trans h.passed.kept.live)

theorem Start.secondLive (h : Start c l v u s) : (withPoints s).ms = none :=
  h.points.1.2.2.2.2.2.2.2.trans h.firstLive

theorem Start.scalars (h : Start c l v u s) :
    Keep (withPoints s) (withScalars s) ∧ (withScalars s).mem = scalarMemory (withPoints s) ∧ (withScalars s).rip = (withPoints s).rip + 54#64 ∧
    (withScalars s).regs.get .rcx = (withPoints s).regs.get .rcx ∧
    (withScalars s).regs.get .rax = (withPoints s).regs.get .rax + ((withPoints s).regs.get .rcx <<< 11) + ((withPoints s).regs.get .rcx <<< 5) + ((withPoints s).regs.get .rcx <<< 5) + ((withPoints s).regs.get .rcx <<< 5) + ((withPoints s).regs.get .rcx <<< 5) := by
  exact scalars_effect (withPoints s) (h.points.1.2.2.2.2.2.2.2.trans h.firstLive)

theorem Start.finish (h : Start c l v u s) :
    Keep (withScalars s) (cpu s) ∧ (cpu s).rip = (withScalars s).rip + 35#64 ∧
    (cpu s).mem = lastMemory (withScalars s) := by
  rw [cpu_eq]
  exact finish_effect (withScalars s) (h.scalars.1.2.2.2.2.2.2.2.trans h.secondLive)

attribute [local irreducible] withStrides withPoints withScalars

theorem Start.keep (h : Start c l v u s) : Keep s (cpu s) :=
  ((h.sizes.1.trans h.points.1).trans h.scalars.1).trans h.finish.1

theorem Start.loop (h : Start c l v u s) : (cpu s).rip = c.base + 299#64 := by
  rw [h.finish.2.1,h.scalars.2.2.1,h.points.2.2.1,h.sizes.2.2.1,h.passed.pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Start.path (h : Start c l v u s) : Path c s (events s) (cpu s) :=
  replay h.passed h.grants

#print axioms Start.keep
#print axioms Start.loop
#print axioms Start.path
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
