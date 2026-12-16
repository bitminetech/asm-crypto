import Proofs.BlsG2InSubgroup.ARMDispatch
import Proofs.BlsG2InSubgroup.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.BlsG2MulNegX.ARM64 (Platform)
open Crypto.BlsG2Mul (Holds)

variable {base : Word} {c d : Invocation base} {s t u v : State} {e f : Trace}
  {n : Site}

theorem advance (a : Cursor c n.val s e) (b : Cursor d n.val t e)
    (len : e.length ≤ budget n.val) (same : Same c.cpu d.cpu) :
    ∃ l r g, g.length ≤ budget (n.val+1) ∧ Cursor c (n.val+1) l g ∧ Cursor d (n.val+1) r g := by
  have left := a.stage (n := n)
  have right := b.stage (n := n)
  have pre := prefix_public n (a.pc.trans b.pc.symm)
    (a.stack.trans (by rw [b.stack,same.stack]))
  rw [←pre] at right
  obtain ⟨l,r,g,steps,lp,rp⟩ := paired (request left.nested left.args left.values)
    (request right.nested right.args right.values) (left.public right same)
  refine ⟨l,r,_,?_,left.next lp,right.next rp⟩
  rw [budget_succ,List.length_append,List.length_append,prefix_length]
  exact Nat.add_le_add (Nat.add_le_add_right len _) steps

theorem run (c d : Invocation base) (same : Same c.cpu d.cpu) (i : Nat) (ok : i ≤ 3) :
    ∃ l r g, g.length ≤ budget i ∧ Cursor c i l g ∧ Cursor d i r g := by
  induction i with
  | zero =>
    have b := initial d
    rw [←start_public same] at b
    refine ⟨_,_,_,?_,initial c,b⟩
    rw [decodedEvents_length]
    exact Nat.le_refl 12
  | succ i ih =>
    obtain ⟨_,_,_,len,a,b⟩ := ih (by omega)
    exact advance (n := ⟨i,ok⟩) a b len same

#print axioms run
end Crypto.BlsG2InSubgroup.ARM64
