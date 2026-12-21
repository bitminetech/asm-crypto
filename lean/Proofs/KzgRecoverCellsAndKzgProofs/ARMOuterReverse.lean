import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterRead

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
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

theorem Head.reverse (h : Head l v u ys i s) (r : RootIndex.Run c j s xs t) :
    Head l v u ys i t := by
  have k : FactorCall.Keep s t := by
    rw [r.stable]
    simp (config := {decide := true}) [FactorCall.Keep,RootIndex.reversedState,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.setPC]
  have m : t.mem = s.mem := by rw [r.stable];rfl
  exact ⟨h.toAt.move (fixed k) m,by rw [m];exact h.digits⟩

structure Reversed (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (lt : i < (absent v).size) (s : State) (xs log : Log) (t : State) : Prop where
  path : Path c s xs (found s)
  reverse : RootIndex.Run c (absent v)[i] (found s) log t
  post : Head l v u ys i t
  bound : xs.length + log.length ≤ 10

theorem Tested.paired (h : Tested c l v u ys i s) (g : Tested c l v w ys i t)
    (a : Lookup c s) (b : Lookup c t) (lt : i < (absent v).size) (sp : (stack u).body = (stack w).body) :
    ∃ xs log m n, Reversed c l v u ys i lt s xs log m ∧ Reversed c l v w ys i lt t xs log n := by
  obtain ⟨one,p,k⟩ := h.lookup a lt
  obtain ⟨two,q,r⟩ := g.lookup b lt
  have eq := h.trace g a b sp
  rw [← eq] at two
  obtain ⟨log,m,n,left,right,count⟩ := k.paired r (Short.absent_lt lt) (p.sp.trans (sp.trans q.sp.symm))
  have limit : (events .load s).length + log.length ≤ 10 := by
    have := length .load s
    omega
  exact ⟨_,log,m,n,⟨one,left,p.reverse left,limit⟩,⟨two,right,q.reverse right,limit⟩⟩

#print axioms Head.reverse
#print axioms Tested.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
