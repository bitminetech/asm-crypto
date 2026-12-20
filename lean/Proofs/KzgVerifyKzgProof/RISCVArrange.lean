import Proofs.KzgVerifyKzgProof.RISCVPrepare

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (arguments argsLog callPC)

structure AtCall (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  ready : Ready l v (memory s) c
  actual : parameters l c s

theorem Before.arrange (h : Before l v base a s c) :
    AtCall l v base a (arguments c s) c := by
  have mem : memory (arguments c s) = memory s := by cases c <;> rfl
  refine ⟨h.at_call,h.registers,?_,by rw [mem]; exact h.ready,h.parameters⟩
  refine ⟨h.step.room,by rw [mem];exact h.step.trail,by rw [mem];exact h.step.saved,?_⟩

  have gp := h.step.fixed.gp
  have tp := h.step.fixed.tp
  cases c <;> constructor <;> simp (config := {decide := true}) [arguments,CPU.reg,CPU.put] at gp tp ⊢ <;> assumption

theorem Before.args (p : Entry l v base a) (h : Before l v base a s c) :
    Replay base s (argsLog c s) (arguments c s) :=
  Wrapper.args_linked c s h.pc (p.image _ h.step.trail.toEffect) (p.code _ h.step.trail.toEffect)

theorem Before.args_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Before l v base a s c) (g : Before l v base b t c)
    (_sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e ≤ 5 ∧
      Replay base s e (arguments c s) ∧
      Replay base t e (arguments c t) := by
  have eq : argsLog c s = argsLog c t := by
    cases c <;> simp only [argsLog,h.pc,g.pc]
  refine ⟨_,?_,h.args p,by rw [eq];exact g.args q⟩
  cases c
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 5 ≤ 5)

#print axioms Before.arrange
#print axioms Before.args
#print axioms Before.args_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
