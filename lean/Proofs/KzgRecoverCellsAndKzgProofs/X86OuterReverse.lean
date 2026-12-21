import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterRead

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

theorem Head.reverse (h : Head l v u ys i s) (r : RootIndex.Run c j s xs t) :
    Head l v u ys i t := by
  have k : FactorCall.Keep s t := by
    exact ⟨r.stable.keep .rsp (by decide) (by decide) (by decide) (by decide),
      r.stable.keep .rbx (by decide) (by decide) (by decide) (by decide),
      r.stable.keep .rbp (by decide) (by decide) (by decide) (by decide),
      r.stable.keep .r12 (by decide) (by decide) (by decide) (by decide),
      r.stable.keep .r13 (by decide) (by decide) (by decide) (by decide),
      r.stable.keep .r14 (by decide) (by decide) (by decide) (by decide),
      r.stable.keep .r15 (by decide) (by decide) (by decide) (by decide),r.stable.live.trans h.live.symm⟩
  have m : t.mem = s.mem := r.stable.mem
  exact ⟨h.toAt.move (fixed k) m,by rw [m];exact h.digits⟩

structure Reversed (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (lt : i < (absent v).size) (s : Cpu) (xs log : Log) (t : Cpu) : Prop where
  path : Path c s xs (found s)
  reverse : RootIndex.Run c (absent v)[i] (found s) log t
  post : Head l v u ys i t
  bound : xs.length + log.length ≤ 57

theorem Tested.paired (h : Tested c l v u ys i s) (g : Tested c l v w ys i t)
    (a : Lookup c s) (b : Lookup c t) (lt : i < (absent v).size) :
    ∃ xs log m n, Reversed c l v u ys i lt s xs log m ∧ Reversed c l v w ys i lt t xs log n := by
  obtain ⟨one,p,k⟩ := h.lookup a lt
  obtain ⟨two,q,r⟩ := g.lookup b lt
  have eq := h.trace g a b
  rw [← eq] at two
  obtain ⟨log,m,n,left,right,count⟩ := k.paired r (Short.absent_lt lt)
  have limit : (events .load s).length + log.length ≤ 57 := by
    have := length .load s
    omega
  exact ⟨_,log,m,n,⟨one,left,p.reverse left,limit⟩,⟨two,right,q.reverse right,limit⟩⟩

#print axioms Head.reverse
#print axioms Tested.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
