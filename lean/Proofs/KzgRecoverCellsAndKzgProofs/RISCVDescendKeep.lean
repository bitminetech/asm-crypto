import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDescendLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : CPU} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

open Crypto.BlsMillerLoop (Unchanged)

structure Fixed (s t : CPU) : Prop where
  regs : bank t = bank s
  limit : t.reg 8 = s.reg 8
  ptr : t.reg 24 = s.reg 24
  ext : t.reg 26 = s.reg 26
  base : t.reg 27 = s.reg 27

structure Preserved (l : Layout) (v : Input) (u s t : CPU) : Prop extends Fixed s t where
  table : Table.State l v (stack u) u.mem s.mem →
    Table.State l v (stack u) u.mem t.mem
  slots : Rows.Kept u s t
  other : ∀ a, a ≠ .short → a ≠ temp true →
    Unchanged s.mem t.mem (area l v a)

theorem Preserved.refl (l : Layout) (v : Input) (u s : CPU) : Preserved l v u s s :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,id,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem Preserved.trans (h : Preserved l v u s t) (g : Preserved l v u t z) :
    Preserved l v u s z :=
  ⟨⟨g.regs.trans h.regs,g.limit.trans h.limit,g.ptr.trans h.ptr,g.ext.trans h.ext,g.base.trans h.base⟩,g.table ∘ h.table,
    h.slots.trans g.slots,fun a ne diff => (h.other a ne diff).trans (g.other a ne diff)⟩

theorem Preserved.call {a : Arena.Area} (r : Table.Room l v (stack u))
    (k : Keep s t)
    (f : Impact l v (stack u) a s.mem t.mem)
    (which : a = .short ∨ a = temp true) : Preserved l v u s t := by
  have fit := r.space.room

  obtain ⟨aa,b,d,e,ff,g,h,_,y,_,ext,z,o⟩ := k
  have regs : bank t = bank s := by
    unfold bank
    rw [Registers.mk.injEq]
    exact ⟨aa,b,d,e,ff,g,h⟩
  refine ⟨⟨regs,o,y,ext,z⟩,fun state => f.update state,
    (f.locals r).sub (Entrance.split fit).savedLocal,?_⟩
  intro b ne diff
  apply f.other r
  rcases which with rfl|rfl
  · exact Ne.symm ne
  · exact Ne.symm diff

#print axioms Preserved.refl
#print axioms Preserved.trans
#print axioms Preserved.call
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
