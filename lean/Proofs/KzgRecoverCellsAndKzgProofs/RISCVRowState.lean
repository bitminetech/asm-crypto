import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowGate
import Proofs.KzgRecoverCellsAndKzgProofs.CellFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals)
open Entrance.Ascending (Ordered)

def expected (l : Layout) (v : Input) (u : CPU) : Registers :=
  ⟨(stack u).body,l.settings,BatchImages.IndexCheck.data l.indices (.recover v),
    (l.cells.payload 2048 v.cells.size).base,l.work + 8,l.result,l.proofs⟩

structure Held (l : Layout) (v : Input) (u s : CPU) : Prop where
  table : Table.State l v (stack u) u.mem s.mem
  regs : bank s = expected l v u
  size : (s.reg 23).toNat = v.cells.size

structure Row (l : Layout) (v : Input) (u : CPU) (i : Nat) (s : CPU) : Prop extends Held l v u s where
  current : s.reg 24 = BitVec.ofNat 64 i

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

theorem Held.start (e : Entry l v u) (h : Ordered c l v u s) : Held l v u s := by
  have k := h.kept
  refine ⟨Table.State.start ⟨e.space,h.valid⟩ k.contents k.outside,?_,?_⟩
  · unfold bank expected
    rw [Registers.mk.injEq]
    exact ⟨k.stack,k.settings,k.indices,k.cells,k.work,k.result,k.proofs⟩
  · exact k.n.trans h.valid.lengths.symm

theorem Held.bindings (h : Held l v u s) : Parse.Bindings l v u s :=
  ⟨congrArg Registers.top h.regs,congrArg Registers.cells h.regs,congrArg Registers.work h.regs⟩

theorem Held.stackEq (h : Held l v u s) (g : Held l v w t)
    (eq : u.reg 2 = w.reg 2) : s.reg 2 = t.reg 2 := by
  rw [h.bindings.sp,g.bindings.sp]
  simp only [stack,eq]

theorem Held.same (h : Held l v u s) (b : bank t = bank s) (m : t.mem = s.mem)
    (n : t.reg 23 = s.reg 23) :
    Held l v u t := by
  refine ⟨?_,b.trans h.regs,?_⟩
  · rw [m]; exact h.table
  · rw [n]; exact h.size

#print axioms Held.start
#print axioms Held.bindings
#print axioms Held.stackEq
#print axioms Held.same
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
