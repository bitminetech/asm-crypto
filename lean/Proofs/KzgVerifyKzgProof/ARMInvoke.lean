import Proofs.KzgVerifyKzgProof.ARMLaunch
import Proofs.KzgVerifyKzgProof.ARMBranch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Same (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr

structure Rights (l : Layout) (v : Input) (base : Address) (a : State) : Prop where
  entry : Entry l v base a

theorem AtCall.paired (p : Entry l v base a) (q : Entry l v base b)
    (h : AtCall l v base fast a s c) (g : AtCall l v base fast b t c) (same : Same a b) :
    ∃ e, List.length e = 1 ∧
      LinkedExecution (imageAt base) s e (entered c base s) ∧
      LinkedExecution (imageAt base) t e (entered c base t) := by

  have left := Wrapper.call_replay c s h.pc (p.image _ h.step.trail.toEffect) h.regs.live
  have right := Wrapper.call_replay c t g.pc (q.image _ g.step.trail.toEffect) g.regs.live
  have eq : s.sp = t.sp := by rw [h.regs.sp,g.regs.sp];simp only [stack,Stack.body,same.sp]
  rw [eq] at left
  exact ⟨_,rfl,left,right⟩

theorem Before.paired (p : Rights l v base a) (q : Rights l v base b)
    (same : Same a b) (h : Before l v base fast a s c) (g : Before l v base fast b t c) :
    ∃ e x y, List.length e ≤ 6 ∧
      LinkedExecution (imageAt base) s e x ∧
      LinkedExecution (imageAt base) t e y ∧
      Launched l v base fast a x c ∧ Launched l v base fast b y c := by
  obtain ⟨e,u,left,right⟩ := h.args_pair p.entry q.entry g same.sp
  have x := h.arrange
  have y := g.arrange
  obtain ⟨f,n,i,j⟩ := x.paired p.entry q.entry y same
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,
    x.launch,y.launch⟩

#print axioms AtCall.paired
#print axioms Before.paired

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
