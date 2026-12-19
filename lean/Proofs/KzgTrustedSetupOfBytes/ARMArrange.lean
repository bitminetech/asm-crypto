import Proofs.KzgTrustedSetupOfBytes.ARMSteady

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (arguments destination args_linked)

structure Indexed (l : Layout v) (base : Address) (fast : Bool) (a s : State) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argsPC c)
  progress : Progress l fast a s (c.prior + i.val)
  cursor : Cursor l s c i.val
  order : c = .lagrange → s.readReg64 .x9 = BitVec.ofNat 64 (c.index i)

structure AtCall (l : Layout v) (base : Address) (fast : Bool) (a s : State) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callPC c)
  progress : Progress l fast a s (c.prior + i.val)
  cursor : Cursor l s c i.val
  input : s.readReg64 .x0 = (c.input l i).base
  output : s.readReg64 .x1 = (c.output l i).base

theorem Loop.pc_at (h : Loop l base fast a s c i.val) :
    s.pc = base + BitVec.ofNat 64 (loopPC c) := by
  rw [h.pc,if_pos i.isLt]

theorem Indexed.destination (h : Indexed l base fast a s c i) :
    Wrapper.destination c s = (c.output l i).base := by
  rw [Series.output_base]
  have count := h.cursor.count
  have out := h.progress.regs.output
  cases c
  · have order := h.order rfl

    simp only [Wrapper.destination,order,out,Series.bias,BitVec.add_zero]
  all_goals
    have dst := h.cursor.output (by decide)
    simp only [Wrapper.destination,count,dst,Series.index]

theorem Indexed.arrive (h : Indexed l base fast a s c i) :
    AtCall l base fast a (arguments c s) c i := by
  have keep := args_preserves c s
  refine ⟨?_,h.progress.keep keep.toSteady,h.cursor.keep keep,?_,?_⟩

  · change s.pc+16 = _
    rw [h.pc,BitVec.add_assoc]
    cases c <;> rfl
  · change s.readReg64 .x23 + s.readReg64 .x24 * _ = _
    rw [h.cursor.data,h.cursor.count,c.input_base]
  · exact h.destination

theorem Indexed.run (p : Entry l base a) (h : Indexed l base fast a s c i) :
    LinkedExecution (imageAt base) s (Wrapper.argsLog s) (arguments c s) :=
  args_linked c s h.pc h.progress.regs.live (p.image _ h.progress.effect)

theorem Indexed.pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp)
    (h : Indexed l base fast a s c i) (j : Indexed l base fast b t c i) :
    ∃ e : List InstructionObservation, e.length ≤ 6 ∧ LinkedExecution (imageAt base) s e (arguments c s) ∧
      LinkedExecution (imageAt base) t e (arguments c t) := by
  have eq : Wrapper.argsLog s = Wrapper.argsLog t := by

    have stk : s.sp = t.sp := by
      rw [h.progress.regs.sp,j.progress.regs.sp]
      simp only [stack,Stack.body,sp]
    rw [Wrapper.argsLog,Wrapper.argsLog,h.pc,j.pc,stk]
  refine ⟨_,?_,h.run p,by rw [eq];exact j.run q⟩
  simp [Wrapper.argsLog,Crypto.BlsExpandMessageXmd.ARM64.observations]

#print axioms Loop.pc_at
#print axioms Indexed.destination
#print axioms Indexed.arrive
#print axioms Indexed.run
#print axioms Indexed.pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
