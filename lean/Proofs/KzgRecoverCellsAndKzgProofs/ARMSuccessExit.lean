import Proofs.KzgRecoverCellsAndKzgProofs.ARMSuccessOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Success
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Publish (After)
open Blocks (returnLog returned Restored)

structure Permit (c : Context) (_u s : State) : Prop where
  image : Installed c s
  exit : ExitTrace.Readable (mark s)

theorem Permit.leave (p : Permit c u s) (h : After c l v u s) :
    Rows.Exit c u (mark s) := by
  obtain ⟨pc,sp,mem,_,live⟩ := effect h
  refine ⟨pc,sp,?_,Blocks.sameImage p.image mem,live,p.exit⟩
  · unfold Rows.Slots
    rw [mem]
    exact h.saved

def trail (s : State) := events s ++ returnLog (mark s)
def finish (s : State) := returned (mark s)

theorem Permit.path (p : Permit c u s) (h : After c l v u s) :
    Path c s (trail s) (finish s) := by
  have head : Path c s (events s) (mark s) :=
    replay (c := c) s h.site p.image (effect h).2.2.2.2
  exact head.append (p.leave h).path

theorem length (s : State) : (trail s).length ≤ 16 := by
  rw [trail,List.length_append,Blocks.returnCost]
  exact of_decide_eq_true rfl

theorem Permit.trace (p : Permit c u s) (q : Permit c w t)
    (h : After c l v u s) (k : After c l v w t)
    (sp : u.sp = w.sp) (link : u.readReg64 .lr = w.readReg64 .lr) :
    trail s = trail t := by
  have top : s.sp = t.sp := by rw [h.top,k.top];simp only [stack,Stack.body,sp]
  rw [trail,trail,same h k top,(p.leave h).trace (q.leave k) sp link]

structure Result (l : Layout) (v : Input) (u t : State) : Prop where
  restore : Restored u t
  status : t.readReg64 .x0 = 0
  answer : Finish.Answer l v t
  inputs : ∀ i, Unchanged u.mem t.mem (l.source i)

theorem Permit.result (p : Permit c u s) (h : After c l v u s) :
    Result l v u (finish s) := by
  obtain ⟨done,rc,m⟩ := (p.leave h).effect
  have eq := m.trans (effect h).2.2.1
  refine ⟨done,rc.trans (effect h).2.2.2.1,?_,?_⟩
  · unfold Finish.Answer Fk20.ARM64.view finish
    rw [eq]
    exact h.answer
  · rw [finish,eq];exact h.inputs

#print axioms Permit.leave
#print axioms Permit.path
#print axioms length
#print axioms Permit.trace
#print axioms Permit.result
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Success
