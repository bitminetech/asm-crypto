import Proofs.KzgRecoverCellsAndKzgProofs.RISCVMoveLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Move
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {site : Site} {c : Context} {s t : CPU} {p q : Address} {n : Nat}

theorem unchanged (s : CPU) : (tick s).reg 8 = s.reg 8 ∧ (tick s).reg 16 = s.reg 16 := by
  by_cases endAt : s.regs[15] + 18446744073709551608#64 = 0#64
  all_goals simp (config := {decide := true}) [tick,iteration,execute,add,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.reg,CPU.put,CPU.write,Width.store,Width.load,
    CPU.advance,endAt]

attribute [local irreducible] tick

structure Counted (site : Site) (c : Context) (p q : Address) (n : Nat)
    (s : CPU) (log : Events) (t : CPU) : Prop extends Result site c p q n s log t where
  count : t.reg 8 = s.reg 8
  outer : t.reg 16 = s.reg 16

theorem Cursor.counted (h : Cursor site c p q n s) (g : Cursor site c p q n t)
    (a : supply c n s) (b : supply c n t) :
    ∃ log m k, Counted site c p q n s log m ∧ Counted site c p q n t log k := by
  induction n generalizing p q s t with
  | zero => exact ⟨_,_,_,⟨h.exit,rfl,rfl⟩,⟨g.exit,rfl,rfl⟩⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
    have eq := same_trace s t (h.pc.trans g.pc.symm) (h.src.trans g.src.symm) (h.dst.trans g.dst.symm)
    refine ⟨_,m,k,⟨h.prepend a first.toResult,first.count.trans (unchanged s).1,first.outer.trans (unchanged s).2⟩,?_⟩
    rw [eq]
    exact ⟨g.prepend b second.toResult,second.count.trans (unchanged t).1,second.outer.trans (unchanged t).2⟩

#print axioms unchanged
#print axioms Cursor.counted
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Move
