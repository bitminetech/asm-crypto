import Proofs.BlsAggregateKeys.RISCVPublic
import Proofs.BlsAggregateKeys.RISCVBegin

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (observations)

set_option maxRecDepth 21000
set_option maxHeartbeats 2800000

variable {s b : Session} {t x : Position}

theorem reached (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b) :
    ∃ e u v, Route s s.first e u ∧ Route b b.first e v ∧
      e.length ≤ (list s.cpu).length * roundBound + 128 ∧
      done s (reference (list s.cpu)) u ∧ done b (reference (list b.cpu)) v := by
  obtain ⟨t,l,c⟩ := s.enter
  obtain ⟨x,r,d⟩ := b.enter
  have pre := capture_public (s := localCPU s s.first) (t := localCPU b b.first)
    same.pc same.stack same.input
  rw [← pre] at r
  have len : (observations capture (localCPU s s.first)).length = 19 :=
    (ops_length _ _).trans (by decide +kernel)
  have pc : (localCPU s t).pc = (localCPU b x).pc := by
    rw [local_pc,local_pc,c.pc,d.pc,same.pc,same.layout]
  have sp : (localCPU s t).reg 2#5 = (localCPU b x).reg 2#5 := by
    rw [local_reg,local_reg,c.active.stack,d.active.stack,same.stack]
  have count : (list s.cpu).length = (header s.cpu).count := Header.count_eq _ _
  have eq := same.keys
  cases keys : list s.cpu with
  | nil =>
    have nil : (header s.cpu).count = 0 := count.symm.trans (by rw [keys];rfl)
    obtain ⟨u,lt,h⟩ := c.empty nil
    obtain ⟨v,rx,g⟩ := d.empty (same.layout ▸ nil)
    have events : observations emptyList (localCPU b x) = observations emptyList (localCPU s t) := by
      rw [empty_events,empty_events,pc]
    rw [events] at rx
    rw [← eq,keys]
    refine ⟨_,u,v,l.append lt,r.append rx,?_,h,g⟩
    rw [List.length_append,len,empty_events]
    exact Nat.le_add_left_of_le (by change 19+2 ≤ 128;decide)
  | cons k tail =>
    have nz : (header s.cpu).count ≠ 0 := by rw [← count,keys,List.length_cons];omega
    obtain ⟨u,lt,h⟩ := c.start nz
    obtain ⟨v,rx,g⟩ := d.start (same.layout ▸ nz)
    obtain ⟨events,size⟩ := initTrace_public pc sp
    rw [← events] at rx
    rw [keys] at h
    rw [← eq,keys] at g
    obtain ⟨e,w,y,a,f,n,fa,fb⟩ := aggregate same ls lb h g
    rw [← eq,keys]
    refine ⟨_,w,y,(l.append lt).append a,(r.append rx).append f,?_,fa,fb⟩
    rw [List.length_append,List.length_append,len,size,Nat.add_comm]
    exact Nat.add_le_add_right n _

#print axioms reached
end Crypto.BlsAggregateKeys.RISCV64
