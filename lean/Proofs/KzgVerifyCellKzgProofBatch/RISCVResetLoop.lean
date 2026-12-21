import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetIter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
open Clear (tick ptr left tick_trace)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)

structure Result (c : Context) (q : Address) (n : Nat) (s : CPU) (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  keep : Arrays.Keep s t
  sum : t.reg 26 = s.reg 26
  data : Totals.Clear q (8*n) s.mem t.mem
  pc : t.pc = c.base + 876#64
  length : log.length = 4*n

attribute [local irreducible] tick

theorem Cursor.exit (h : Cursor c q 0 s) : Result c q 0 s [] s := by
  exact ⟨.nil _,by simp [Arrays.Keep],rfl,Totals.Clear.empty _ _,h.pc,rfl⟩

theorem Cursor.prepend {f : CPU} {log : Events}
    (h : Cursor c q (n+1) s) (a : supply c (n+1) s)
    (tail : Result c (q+8#64) n (tick s) log f) :
    Result c q (n+1) s (observations (code .iter) s ++ log) f := by
  obtain ⟨_,_,keep,reg,mem⟩ := h.next a
  refine ⟨(h.path a).append tail.path,keep.trans tail.keep,tail.sum.trans reg,?_,tail.pc,?_⟩
  · have fit : 8 + 8*n < 2^64 := by
      have := h.count
      have := (left s).isLt
      omega
    rw [show 8*(n+1) = 8 + 8*n by omega]
    exact mem.extend tail.data fit
  · rw [List.length_append,tail.length]
    change 4 + 4*n = _
    omega

theorem Cursor.paired (h : Cursor c q n s) (g : Cursor c q n t)
    (a : supply c n s) (b : supply c n t) :
    ∃ log m k, Result c q n s log m ∧ Result c q n t log k := by
  induction n generalizing q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
    have eq := tick_trace s t (h.pc.trans g.pc.symm) (h.dst.trans g.dst.symm)
    refine ⟨_,m,k,h.prepend a first,?_⟩
    change observations (code .iter) s = observations (code .iter) t at eq
    rw [eq]
    exact g.prepend b second

#print axioms Cursor.exit
#print axioms Cursor.prepend
#print axioms Cursor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
