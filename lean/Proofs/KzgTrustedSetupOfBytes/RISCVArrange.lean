import Proofs.KzgTrustedSetupOfBytes.RISCVSteady

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (arguments destination args_linked)

structure Indexed (l : Layout v) (base : Addr) (a s : CPU) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argsPC c)
  progress : Progress l a s (c.prior + i.val)
  cursor : Cursor l s c i.val
  order : c = .lagrange → s.reg 14 = BitVec.ofNat 64 (c.index i)

structure AtCall (l : Layout v) (base : Addr) (a s : CPU) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callPC c)
  progress : Progress l a s (c.prior + i.val)
  cursor : Cursor l s c i.val
  input : s.reg 10 = (c.input l i).base
  output : s.reg 11 = (c.output l i).base

theorem Loop.pc_at (h : Loop l base a s c i.val) :
    s.pc = base + BitVec.ofNat 64 (loopPC c) := by
  rw [h.pc,if_pos i.isLt]

theorem Indexed.destination (h : Indexed l base a s c i) :
    Wrapper.destination c s = (c.output l i).base := by
  rw [Series.output_base]
  have count := h.cursor.count
  have out := h.progress.regs.output
  cases c
  · have order := h.order rfl

    simp only [Wrapper.destination,order,out,Series.bias,BitVec.add_zero,BitVec.add_comm]
  all_goals
    have dst := h.cursor.output (by decide)
    simp only [Wrapper.destination,count,dst,Series.index,BitVec.add_comm]

theorem Indexed.arrive (h : Indexed l base a s c i) :
    AtCall l base a (arguments c s) c i := by
  have keep := args_preserves c s
  refine ⟨?_,h.progress.keep keep.toSteady,h.cursor.keep keep,?_,?_⟩

  · change s.pc+20 = _
    rw [h.pc,BitVec.add_assoc]
    cases c <;> rfl
  · have e : (arguments c s).reg 10 = s.reg 22 * BitVec.ofNat 64 c.width + s.reg 21 := by
      simp (config := {decide := true}) [arguments,CPU.reg,CPU.put]
    rw [e,h.cursor.data,h.cursor.count,c.input_base,BitVec.add_comm]
  · have e : (arguments c s).reg 11 = Wrapper.destination c s := by
      simp (config := {decide := true}) [arguments,CPU.reg,CPU.put]
    exact e.trans h.destination

theorem Indexed.run (p : Entry l base a) (h : Indexed l base a s c i) :
    Replay base s (Wrapper.argsLog s) (arguments c s) :=
  args_linked c s h.pc (p.image _ h.progress.effect) (p.code _ h.progress.effect)

theorem Indexed.pair (p : Entry l base a) (q : Entry l base b)
    (h : Indexed l base a s c i) (j : Indexed l base b t c i) :
    ∃ e : List (List Access), e.length ≤ 6 ∧ Replay base s e (arguments c s) ∧
      Replay base t e (arguments c t) := by
  have eq : Wrapper.argsLog s = Wrapper.argsLog t := by
    rw [Wrapper.argsLog,Wrapper.argsLog,h.pc,j.pc]
  refine ⟨_,?_,h.run p,by rw [eq];exact j.run q⟩
  simp [Wrapper.argsLog]

#print axioms Loop.pc_at
#print axioms Indexed.destination
#print axioms Indexed.arrive
#print axioms Indexed.run
#print axioms Indexed.pair

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
