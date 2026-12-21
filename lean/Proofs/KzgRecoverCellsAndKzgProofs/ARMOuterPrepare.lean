import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterPick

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


attribute [local irreducible] polynomial key run Vanishing.root

structure Prepared (c : Context) (l : Layout) (v : Input) (u r : State) (ys : List CosetEvals)
    (i : Nat) (hi : i < (absent v).size) (xs : Log) (s : State) : Prop where
  trail : Trail c l v u r ys .descend i xs s
  post : At l v u ys i s
  current : FactorCall.Current l v u (polynomial v i) (Vanishing.root (key v i hi)) i s
  pc : s.pc = c.base + 556#64

theorem prepare (a : Rights c l v u r ys) (b : Rights c l v w z ys)
    (st : (stack u).body = (stack w).body) {hi : i < (absent v).size}
    (h : Carry c l v u r ys i hi xs s) (k : Carry c l v w z ys i hi xs t) :
    ∃ log : Log, ∃ m n, Prepared c l v u r ys i hi log m ∧ Prepared c l v w z ys i hi log n ∧
      log.length ≤ xs.length + 40 := by
  have eq := lead_trace s t (h.pc.trans k.pc.symm)
    (h.post.sp.trans (st.trans k.post.sp.symm))
  have lhs := (a.lead h.trail).path h.pc
  have rhs := (b.lead k.trail).path k.pc
  rw [← eq] at rhs
  have left := h.trail.lead lhs
  have right := k.trail.lead rhs
  obtain ⟨one,src⟩ := h.post.args h.pc
  obtain ⟨two,other⟩ := k.post.args k.pc
  have room := one.data.table.room
  have lt := Nat.lt_of_lt_of_le hi (Short.absent_size room.ready)
  obtain ⟨zs,m,n,copy,copy'⟩ := src.pair other (a.shift left) (b.shift right)
    (Short.leadFits room lt) one.live two.live (one.sp.trans (st.trans two.sp.symm))
  obtain ⟨next,pc⟩ := one.shift copy
  obtain ⟨next',pc'⟩ := two.shift copy'
  have l := left.shift copy
  have d := right.shift copy'
  have first := (a.count l).path pc
  have second := (b.count d).path pc'
  have same := count_trace m n (pc.trans pc'.symm)
    (next.sp.trans (st.trans next'.sp.symm))
  rw [← same] at second
  obtain ⟨v₁,c₁,p₁⟩ := next.enter pc
  obtain ⟨v₂,c₂,p₂⟩ := next'.enter pc'
  refine ⟨_,_,_,⟨l.count first,v₁,c₁,p₁⟩,⟨d.count second,v₂,c₂,p₂⟩,?_⟩
  simp only [List.length_append,copy.length]
  have := length .lead s
  have lim := length .count m
  omega

#print axioms prepare
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
