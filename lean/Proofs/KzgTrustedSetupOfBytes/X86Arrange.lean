import Proofs.KzgTrustedSetupOfBytes.X86Steady

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (arguments destination args_linked)

open Wrapper (arithmeticFamily argsOps log)

structure Indexed (l : Layout v) (base : Val) (a s : Cpu) (c : Series) (i : Fin c.count) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (argsPC c)
  progress : Progress l a s (c.prior + i.val)
  cursor : Cursor l s c i.val
  order : c = .lagrange → s.regs.get .rsi = BitVec.ofNat 64 (c.index i)

structure AtCall (l : Layout v) (base : Val) (a s : Cpu) (c : Series) (i : Fin c.count) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callPC c)
  progress : Progress l a s (c.prior + i.val)
  cursor : Cursor l s c i.val
  input : s.regs.get .rdi = (c.input l i).base
  output : s.regs.get .rsi = (c.output l i).base

theorem Loop.pc_at (h : Loop l base a s c i.val) :
    s.rip = base + BitVec.ofNat 64 (loopPC c) := by
  rw [h.pc,if_pos i.isLt]

theorem Indexed.destination (h : Indexed l base a s c i) :
    Wrapper.destination c s = (c.output l i).base := by
  rw [Series.output_base]
  have count := h.cursor.count
  have out := h.progress.regs.output
  cases c
  · have order := h.order rfl

    simp only [Wrapper.destination,order,out,Series.bias,BitVec.add_zero]
  all_goals
    simp only [Wrapper.destination,count,out,Series.index,BitVec.add_assoc]
    rw [BitVec.add_comm (BitVec.ofNat 64 i.val * _)]

theorem Indexed.arrive (h : Indexed l base a s c i) :
    AtCall l base a (arguments c s) c i := by
  have keep := args_preserves c s h.progress.regs.live
  refine ⟨?_,h.progress.keep keep.toSteady,h.cursor.keep keep,?_,?_⟩

  · rw [(Wrapper.args_effect c s h.progress.regs.live).2.2.1,h.pc,BitVec.add_assoc]
    cases c <;> rfl
  · rw [(Wrapper.args_effect c s h.progress.regs.live).1,h.cursor.data,h.cursor.count,c.input_base,
      BitVec.add_comm]
  · exact (Wrapper.args_effect c s h.progress.regs.live).2.1.trans h.destination

theorem Indexed.run (p : Entry l base fast auth a) (h : Indexed l base a s c i) :
    LinkedReplay (arithmeticFamily fast base) auth s (log (argsOps c) s.rip) (arguments c s) :=
  args_linked c h.pc h.progress.regs.live (p.image _ h.progress.effect) p.code

theorem Indexed.pair (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (h : Indexed l base a s c i) (j : Indexed l base b t c i) :
    ∃ e : List Event, e.length ≤ 6 ∧ LinkedReplay (arithmeticFamily fast base) auth s e (arguments c s) ∧
      LinkedReplay (arithmeticFamily fast base) right t e (arguments c t) := by
  have eq : log (argsOps c) s.rip = log (argsOps c) t.rip := by
    rw [h.pc,j.pc]
  refine ⟨_,?_,h.run p,by rw [eq];exact j.run q⟩
  rw [Wrapper.log_length]; cases c <;> decide

#print axioms Loop.pc_at
#print axioms Indexed.destination
#print axioms Indexed.arrive
#print axioms Indexed.run
#print axioms Indexed.pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
