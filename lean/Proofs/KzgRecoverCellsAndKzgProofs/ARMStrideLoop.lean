import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideRound

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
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

open Short (full sparse target)
open Arena (VectorAt)

attribute [local irreducible] move full sparse

structure End (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop extends Filled l v u ys (full v).size s where
  pc : s.pc = c.base + 720#64

theorem loop {i : Nat} {xs : Log} {s t : State}
    (a : Rights c l v u ys r) (b : Rights c l v w ys z)
    (st : (stack u).body = (stack w).body) (le : i ≤ (full v).size)
    (p : Path c r xs s) (q : Path c z xs t)
    (h : Cursor c l v u ys i s) (k : Cursor c l v w ys i t) :
    ∃ log : Log, ∃ m n, Path c r log m ∧ Path c z log n ∧ End c l v u ys m ∧ End c l v w ys n ∧
      log.length ≤ xs.length + ((full v).size - i) * 42 + 6 := by
  obtain ⟨log,f,g,j,d,len⟩ := h.test (a.test p h le) (b.test q k le) k st le
  have left := p.append f
  have right := q.append g
  by_cases hi : i < (full v).size
  · obtain ⟨tr,m,n,f₁,g₁,h₁,k₁,len₁⟩ := round a b st hi left right j d
    obtain ⟨ys',p',q',one,two,x,y,len₂⟩ := loop (i := i+1) a b st hi f₁ g₁ h₁ k₁
    rw [List.length_append] at len₁
    exact ⟨ys',p',q',one,two,x,y,by omega⟩
  · have eq : i = (full v).size := by omega
    subst i
    refine ⟨_,_,_,left,right,⟨j.toFilled,by simpa using j.pc⟩,⟨d.toFilled,by simpa using d.pc⟩,?_⟩
    rw [List.length_append];omega
termination_by (full v).size - i
decreasing_by omega

theorem Rights.paired (a : Rights c l v u ys r) (b : Rights c l v w ys z)
    (st : (stack u).body = (stack w).body) (h : Empty c l v u ys r) (k : Empty c l v w ys z) :
    ∃ log : Log, ∃ m n, Path c r log m ∧ Path c z log n ∧ End c l v u ys m ∧ End c l v w ys n ∧
      log.length ≤ 2742 := by
  have p := a.init.path h.pc
  have q := b.init.path k.pc
  have eq := trace .init r z (h.pc.trans k.pc.symm) (h.sp.trans (st.trans k.sp.symm))
    (by intro h;cases h)
  rw [← eq] at q
  obtain ⟨log,m,n,left,right,x,y,len⟩ := loop a b st (Nat.zero_le _) p q h.start k.start
  have lim := Short.absent_size h.data.table.room.ready
  have sz := Short.fullSize v
  have := length .init r
  exact ⟨log,m,n,left,right,x,y,by omega⟩

#print axioms loop
#print axioms Rights.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
