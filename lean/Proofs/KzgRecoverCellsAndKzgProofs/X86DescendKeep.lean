import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : Cpu} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

open Crypto.BlsMillerLoop (Unchanged)

structure Fixed (s t : Cpu) : Prop where
  regs : bank t = bank s
  live : t.ms = s.ms
  outer : t.mem.readSize .q (t.regs.get .rsp + 8#64) = s.mem.readSize .q (s.regs.get .rsp + 8#64)
  limit : t.mem.readSize .q (t.regs.get .rsp + 24#64) = s.mem.readSize .q (s.regs.get .rsp + 24#64)

structure Preserved (l : Layout) (v : Input) (u s t : Cpu) : Prop extends Fixed s t where
  table : Table.State l v (stack u) (byteView u.mem) (byteView s.mem) →
    Table.State l v (stack u) (byteView u.mem) (byteView t.mem)
  slots : Rows.Kept u s t
  other : ∀ a, a ≠ .short → a ≠ temp false →
    Unchanged (byteView s.mem) (byteView t.mem) (area l v a)

theorem Preserved.refl (l : Layout) (v : Input) (u s : Cpu) : Preserved l v u s s :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,id,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem Preserved.trans (h : Preserved l v u s t) (g : Preserved l v u t z) :
    Preserved l v u s z :=
  ⟨⟨g.regs.trans h.regs,g.live.trans h.live,g.outer.trans h.outer,g.limit.trans h.limit⟩,g.table ∘ h.table,
    h.slots.trans g.slots,fun a ne diff => (h.other a ne diff).trans (g.other a ne diff)⟩

theorem Preserved.call {a : Arena.Area} (r : Table.Room l v (stack u))
    (sp : s.regs.get .rsp = (stack u).body) (k : Keep s t)
    (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem))
    (which : a = .short ∨ a = temp false) : Preserved l v u s t := by
  have fit := r.space.room
  have word (off : Address) (lt : off.toNat ≤ 24) :
      t.mem.readSize .q (t.regs.get .rsp + off) = s.mem.readSize .q (s.regs.get .rsp + off) := by
    have loc := FactorCall.location fit off lt
    rw [k.1,sp,Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    exact Crypto.BlsPairingCheck.keep_word (a := (stack u).body + off)
      (fun q hit => f.locals r q (loc.2 q hit)) loc.1
  obtain ⟨aa,b,d,e,ff,g,h,o⟩ := k
  have regs : bank t = bank s := by
    unfold bank
    rw [Registers.mk.injEq]
    exact ⟨aa,b,d,e,ff,g,h⟩
  refine ⟨⟨regs,o,word 8#64 (by decide),word 24#64 (by decide)⟩,fun state => f.update state,
    (f.locals r).sub (Entrance.split fit).savedLocal,?_⟩
  intro b ne diff
  apply f.other r
  rcases which with rfl|rfl
  · exact Ne.symm ne
  · exact Ne.symm diff

#print axioms Preserved.refl
#print axioms Preserved.trans
#print axioms Preserved.call
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
