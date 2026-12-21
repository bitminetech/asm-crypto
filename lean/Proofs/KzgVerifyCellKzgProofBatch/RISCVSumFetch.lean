import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumLookup

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

open Table (Prefix)

open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {y : Values} {p : Prefix} {i : Nat}

structure Fetch (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : CPU) (i : Nat) (s : CPU) : Prop extends Cursor c l v p y u i s where
  lt : i < v.commitments.size
  lookup : Grants c .lookup (tested s)

def located (s : CPU) := found (tested s)

theorem Fetch.addr (h : Fetch c l v p y u i s) :
    slot (tested s) = (Table.cell l v 1 i).base := by
  obtain ⟨keep,mem,_,idx⟩ := h.toCursor.effect
  have table : s.mem.read64 ((stack u).body + 8#64) = (Columns.area l v 1).base :=
    h.bank.columns 1
  have number : s.reg 25 = BitVec.ofNat 64 i := by rw [← h.idx]; simp
  rw [slot,keep.1,h.bank.sp,mem,table,idx,number]
  change _ = (Columns.area l v 1).base + BitVec.ofNat 64 (8 * i)
  rw [BitVec.ofNat_mul,BitVec.mul_comm (BitVec.ofNat 64 8)]
  exact congrArg _ (BitVec.shiftLeft_eq_mul_twoPow _ _)

theorem Fetch.effect (h : Fetch c l v p y u i s) :
    let t := located s
    t.pc = c.base + 684#64 ∧ Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.reg 25 = BitVec.ofNat 64 i ∧
    t.reg 6 = BitVec.ofNat 64 (p.places[i]'(h.lt.trans_eq h.totals.batch.places.symm)) := by
  obtain ⟨keep,mem,pc,idx⟩ := h.toCursor.effect
  obtain ⟨after,k,m,j,place⟩ := lookup_effect (tested s)
  refine ⟨?_,keep.trans k,m.trans mem,?_,?_⟩
  · rw [located,after,pc,if_pos h.lt,BitVec.add_assoc];rfl
  · rw [located,j,idx,← h.idx]; simp
  · rw [located,place,h.addr,mem]
    exact h.source.table.places i _

theorem Fetch.path (h : Fetch c l v p y u i s) :
    Path c (tested s) (observations (code .lookup) (tested s)) (located s) := by
  obtain ⟨keep,mem,pc,_⟩ := h.toCursor.effect
  rw [if_pos h.lt] at pc
  exact replay (c := c) .lookup (tested s) pc (Blocks.sameImage h.image mem)
    h.lookup

theorem Fetch.paired (h : Fetch c l v p y u i s) (g : Fetch c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (located s) ∧ Path c t log (located t) ∧ log.length = 5 := by
  obtain ⟨log,left,right,n⟩ := h.toCursor.pair g.toCursor same
  have pc := (h.toCursor.effect).2.2.1.trans (g.toCursor.effect).2.2.1.symm
  have sp := (h.toCursor.effect).1.1.trans
    (h.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans
      (g.bank.sp.symm.trans (g.toCursor.effect).1.1.symm)))
  have eq : observations (code .lookup) (tested s) = observations (code .lookup) (tested t) := by
    rw [lookup_trace (tested s),lookup_trace (tested t),
      pc,sp,h.addr,g.addr]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

#print axioms Fetch.addr
#print axioms Fetch.effect
#print axioms Fetch.path
#print axioms Fetch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
