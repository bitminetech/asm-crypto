import Proofs.BlsCoreVerifyPoint.ARMParseRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

structure Arrived (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) (site : CallSite) : Prop where
  landing : Landing l msg (stack a) base site s
  trail : Trail l (stack a) (memory (start a)) (memory s)

theorem Progress.arrive (_p : Entry l msg dst base a) (site : CallSite)
    (h : Progress l msg base a s site.start) :
    Arrived l msg base a (entered site s) site ∧
      Unchanged (memory s) (memory (entered site s)) l.work ∧
      Unchanged (memory s) (memory (entered site s)) l.out := by
  refine ⟨⟨h.regs.invoke site h.pc,?_⟩,?_⟩
  · rw [invocation_memory base site s h.pc]
    exact h.trail
  · rw [invocation_memory base site s h.pc]
    exact ⟨.refl _ _,.refl _ _⟩

theorem Progress.jump_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (site : CallSite) (h : Progress l msg base a s site.start)
    (j : Progress l msg base b t site.start) (same : (a.sp) = (b.sp)) :
    ∃ e : List InstructionObservation, e.length ≤ 6 ∧ LinkedExecution (imageAt base) s e (entered site s) ∧
      LinkedExecution (imageAt base) t e (entered site t) := by
  have eq : (stack a).body = (stack b).body := by simp only [stack,Stack.body,same]
  obtain ⟨e,n,x,y⟩ := invoke_paired site h.pc j.pc h.regs.live j.regs.live
    (by rw [h.regs.stack,j.regs.stack,eq]) (p.image _ (h.effect p)) (q.image _ (j.effect q))
  exact ⟨e,n,x,y⟩

#print axioms Progress.arrive
#print axioms Progress.jump_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
