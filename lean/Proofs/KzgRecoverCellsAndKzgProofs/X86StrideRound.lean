import Proofs.KzgRecoverCellsAndKzgProofs.X86StridePlace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

attribute [local irreducible] move full sparse

structure Rights (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (r : Cpu) : Prop where
  init : Access c .init r
  test : ∀ {xs s i}, Path c r xs s → Cursor c l v u ys i s → i ≤ (full v).size → Test c s
  args : ∀ {xs s i}, Path c r xs s → Tested c l v u ys i s → i < (full v).size → Access c .args s
  copy : ∀ {xs s i}, Path c r xs s → Placed c l v u ys i s → i < (full v).size → Permit c s
  back : ∀ {xs s i}, Path c r xs s → Filled l v u ys (i+1) s →
    index s = BitVec.ofNat 64 i → s.rip = c.base + 866#64 → Back c s

theorem Cursor.test (a : Test c s) (b : Test c t)
    (h : Cursor c l v u ys i s) (k : Cursor c l v w ys i t)
    (st : (stack u).body = (stack w).body) (le : i ≤ (full v).size) :
    ∃ xs : Log, Path c s xs (move .test s) ∧ Path c t xs (move .test t) ∧
      Tested c l v u ys i (move .test s) ∧ Tested c l v w ys i (move .test t) ∧ xs.length ≤ 6 := by
  have eq := trace .test s t h.live k.live (h.pc.trans k.pc.symm) (h.sp.trans (st.trans k.sp.symm))
    (fun _ => ⟨h.ix.trans k.ix.symm,h.limit.trans k.limit.symm⟩)
  exact ⟨_,a.path h.pc,eq.symm ▸ b.path k.pc,h.step le a,k.step le b,length _ _⟩

theorem round (a : Rights c l v u ys r) (b : Rights c l v w ys z)
    (st : (stack u).body = (stack w).body) (hi : i < (full v).size)
    (p : Path c r xs s) (q : Path c z xs t)
    (h : Tested c l v u ys i s) (k : Tested c l v w ys i t) :
    ∃ log : Log, ∃ m n, Path c r log m ∧ Path c z log n ∧
      Cursor c l v u ys (i+1) m ∧ Cursor c l v w ys (i+1) n ∧ log.length ≤ xs.length + 36 := by
  have pc₁ := h.pc
  have pc₂ := k.pc
  rw [if_pos hi] at pc₁ pc₂
  have one := (a.args p h hi).path pc₁
  have two := (b.args q k hi).path pc₂
  have eq := trace .args s t h.live k.live (pc₁.trans pc₂.symm) (h.sp.trans (st.trans k.sp.symm)) (by intro h;cases h)
  rw [← eq] at two
  have left := p.append one
  have right := q.append two
  have l₁ := h.place hi
  have l₂ := k.place hi
  have v₁ := a.copy left l₁ hi
  have v₂ := b.copy right l₂ hi
  obtain ⟨log,m,n,g,f⟩ := l₁.addr.pair l₂.addr v₁ v₂ (Short.strideFits h.data.table.room hi)
    l₁.live l₂.live
  obtain ⟨h₁,ix,pc⟩ := l₁.write hi g
  obtain ⟨h₂,jx,other⟩ := l₂.write hi f
  have d₁ := left.append g.path
  have d₂ := right.append f.path
  have b₁ := a.back d₁ h₁ ix pc
  have b₂ := b.back d₂ h₂ jx other
  have ret := b₂.path other
  have same := trace .back m n h₁.live h₂.live (pc.trans other.symm) (h₁.sp.trans (st.trans h₂.sp.symm))
    (by intro h;cases h)
  rw [← same] at ret
  refine ⟨_,_,_,d₁.append (b₁.path pc),d₂.append ret,h₁.next ix pc b₁,h₂.next jx other b₂,?_⟩
  simp only [List.length_append,g.length]
  have := length .args s
  have lim := length .back m
  omega

#print axioms Cursor.test
#print axioms round
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
