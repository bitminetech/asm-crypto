import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterInit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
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


attribute [local irreducible] run polynomial

structure AccessOne (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  first : Seed c s
  one : One c (run .seed s)
  unit : UnitAt c l v (run .seed s)
  zero : ∀ {xs t}, First c l v (run .seed s) xs t → Access c .zero t

structure Began (c : Context) (l : Layout) (v : Input) (s : Cpu) (xs : Log) (r : Cpu) : Prop where
  replay : ∃ a b d t, Path c s a (run .seed s) ∧ First c l v (run .seed s) b t ∧
    Path c t d (run .zero t) ∧ r = run .zero t ∧ xs = a ++ b ++ d

theorem AccessOne.paired (a : AccessOne c l v s) (b : AccessOne c l v t)
    (h : Scan.End c l v u ys s) (k : Scan.End c l v w ys t) (st : (stack u).body = (stack w).body) :
    ∃ xs : Log, ∃ m n, Began c l v s xs m ∧ Began c l v t xs n ∧ xs.length ≤ 40 ∧
      Head l v u ys 0 m ∧ Head l v w ys 0 n ∧ m.rip = c.base + 482#64 ∧
      n.rip = c.base + 482#64 := by
  have left := StateAt.start h
  have right := StateAt.start k
  have ps := a.first.path h.2
  have pt := b.first.path k.2
  have eq := seed_trace s t left.live right.live (h.2.trans k.2.symm)
    (left.sp.trans (st.trans right.sp.symm))
  rw [← eq] at pt
  obtain ⟨p,src⟩ := a.first.prime h
  obtain ⟨q,dst⟩ := b.first.prime k
  obtain ⟨log,j,f,cp,cq⟩ := src.pair dst a.one b.one a.unit.fit p.live q.live
  obtain ⟨l₁,d₁,pc₁⟩ := p.init a.unit cp
  obtain ⟨l₂,d₂,pc₂⟩ := q.init b.unit cq
  have xx := (a.zero cp).path pc₁
  have yy := (b.zero cq).path pc₂
  have same := zero_trace j f l₁.live l₂.live (pc₁.trans pc₂.symm)
    (l₁.sp.trans (st.trans l₂.sp.symm))
  rw [← same] at yy
  obtain ⟨u₁,v₁⟩ := l₁.zero d₁ pc₁
  obtain ⟨u₂,v₂⟩ := l₂.zero d₂ pc₂
  refine ⟨_,_,_,⟨⟨_,_,_,j,ps,cp,xx,rfl,rfl⟩⟩,⟨⟨_,_,_,f,pt,cq,yy,rfl,rfl⟩⟩,?_,u₁,u₂,v₁,v₂⟩
  simp only [List.length_append,cp.length]
  have := length .seed s
  have lim := length .zero j
  omega

#print axioms AccessOne.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
