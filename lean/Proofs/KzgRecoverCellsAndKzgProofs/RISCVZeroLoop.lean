import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroCursor

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {site : Site} {c : Context} {s t : CPU} {q : Address} {n : Nat}
abbrev Events := Transform.Log

theorem tick_trace (s t : CPU) (pc : s.pc = t.pc) (p : ptr s = ptr t) :
    observations iteration s = observations iteration t := by
  simp (config := {decide := true}) [ptr,CPU.reg] at p
  simp (config := {decide := true}) [observations,iteration,ins,lift,add,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.write,CPU.put,CPU.reg,pc,p]

#print axioms tick_trace

structure Result (site : Site) (c : Context) (q : Address) (n : Nat) (s : CPU) (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  keep : Transform.Keep s t
  sum : t.reg 26 = s.reg 26 ∧ t.reg 25 = s.reg 25
  data : Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear q (8*n) s.mem t.mem
  pc : t.pc = c.base + site.after
  length : log.length = 4*n

attribute [local irreducible] tick

theorem Cursor.exit (h : Cursor site c q 0 s) : Result site c q 0 s [] s := by
  exact ⟨.nil _,by simp [Transform.Keep],⟨rfl,rfl⟩,Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear.empty _ _,h.pc,rfl⟩

theorem Cursor.prepend {f : CPU} {log : Events}
    (h : Cursor site c q (n+1) s) (a : supply c (n+1) s)
    (tail : Result site c (q+8#64) n (tick s) log f) :
    Result site c q (n+1) s (observations iteration s ++ log) f := by
  obtain ⟨_,_,keep,reg,mem⟩ := h.next a
  refine ⟨(h.path a).append tail.path,keep.trans tail.keep,⟨tail.sum.1.trans reg.1,tail.sum.2.trans reg.2⟩,?_,tail.pc,?_⟩
  · have fit : 8 + 8*n < 2^64 := by
      have := h.count
      have := (left s).isLt
      omega
    rw [show 8*(n+1) = 8 + 8*n by omega]
    exact mem.extend tail.data fit
  · rw [List.length_append,tail.length]
    change 4 + 4*n = _
    omega

theorem Cursor.paired (h : Cursor site c q n s) (g : Cursor site c q n t)
    (a : supply c n s) (b : supply c n t) :
    ∃ log m k, Result site c q n s log m ∧ Result site c q n t log k := by
  induction n generalizing q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
    have eq := tick_trace s t (h.pc.trans g.pc.symm) (h.dst.trans g.dst.symm)
    refine ⟨_,m,k,h.prepend a first,?_⟩
    rw [eq]
    exact g.prepend b second

#print axioms Cursor.exit
#print axioms Cursor.prepend
#print axioms Cursor.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
