import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroRun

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

open Crypto.BlsXmd.RISCV64 (mov)

theorem tick_count (s : CPU) : (tick s).reg 8 = s.reg 8 := by
  by_cases endAt : s.regs[15] + 18446744073709551608#64 = 0#64
  all_goals simp (config := {decide := true}) [tick,iteration,execute,ins,lift,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance,Branch.taken,endAt]

theorem setup_count (s : CPU) : (setup .coefficients s).reg 8 = s.reg 8 := by
  simp (config := {decide := true}) [setup,code,execute,ins,lift,mov,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance]

attribute [local irreducible] tick setup

theorem Cursor.counted (h : Cursor site c q n s) (g : Cursor site c q n t)
    (a : supply c n s) (b : supply c n t) :
    ∃ log m k, Result site c q n s log m ∧ Result site c q n t log k ∧
      m.reg 8 = s.reg 8 ∧ k.reg 8 = t.reg 8 := by
  induction n generalizing q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit,rfl,rfl⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second,left,right⟩ := ih one.1 two.1 one.2.1 two.2.1
    have eq := tick_trace s t (h.pc.trans g.pc.symm) (h.dst.trans g.dst.symm)
    exact ⟨_,m,k,h.prepend a first,eq.symm ▸ g.prepend b second,
      left.trans (tick_count s),right.trans (tick_count t)⟩

theorem Start.counted (h : Start .coefficients c q s) (g : Start .coefficients c q t) :
    ∃ xs log a b, Run .coefficients c q s xs log a ∧ Run .coefficients c q t xs log b ∧
      a.reg 8 = s.reg 8 ∧ b.reg 8 = t.reg 8 := by
  have path := g.path
  rw [← h.trace g] at path
  obtain ⟨log,a,b,one,two,left,right⟩ := h.cursor.counted g.cursor h.writable g.writable
  exact ⟨_,log,_,_,⟨h,h.path,rfl,one⟩,⟨g,path,rfl,two⟩,
    left.trans (setup_count s),right.trans (setup_count t)⟩

#print axioms tick_count
#print axioms setup_count
#print axioms Cursor.counted
#print axioms Start.counted
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
