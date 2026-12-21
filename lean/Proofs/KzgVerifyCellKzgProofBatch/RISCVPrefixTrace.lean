import Proofs.KzgVerifyCellKzgProofBatch.RISCVScreenTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance

open Crypto.Kzg.BatchImages.RISCV64 (startCode)
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame)
open Payload (ops pointer)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op observations flow_fragment PublicFlow)

variable {l : Layout} {v : Input} {s t : CPU}


private theorem samePayload (u w : CPU)
    (left : CountChecks.frame u = expected l s) (right : CountChecks.frame w = expected l t)
    (pos : u.pc = w.pc) :
    observations ops u = observations ops w := by
  unfold CountChecks.frame expected at left right
  rw [Frame.mk.injEq] at left right
  obtain ⟨mem,sp,ptr,_,_,keys,_⟩ := left
  obtain ⟨mem',sp',ptr',_,_,keys',_⟩ := right
  have indices : u.reg 19 = l.indices.area.base := congrFun ptr .indices
  have indices' : w.reg 19 = l.indices.area.base := congrFun ptr' .indices
  have cells : u.reg 20 = l.cells.area.base := congrFun ptr .cells
  have cells' : w.reg 20 = l.cells.area.base := congrFun ptr' .cells
  have proofs : u.reg 21 = l.proofs.area.base := congrFun ptr .proofs
  have proofs' : w.reg 21 = l.proofs.area.base := congrFun ptr' .proofs
  have ready : PublicFlow [18#5,19#5,20#5,21#5] u w := by
    refine ⟨pos,?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact keys.trans keys'.symm
    · exact indices.trans indices'.symm
    · exact cells.trans cells'.symm
    · exact proofs.trans proofs'.symm
  exact (flow_fragment (ops := ops) (after := []) (by decide +kernel) ready).1

def prefixLog (s : CPU) := screen s ++ observations ops (compared s).1

private theorem cost (code : List Op) (s : CPU) :
    (observations code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations,List.length_cons,ih]

attribute [local irreducible] compared

theorem Entry.prefixTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (space : required v.commitments.size ≤ v.capacity) (same : Counts.Matches v) :
    prefixLog s = prefixLog t ∧ (prefixLog s).length = 43 := by
  obtain ⟨p,f,n⟩ := h.compare space
  obtain ⟨q,d,_⟩ := g.compare space
  constructor
  · rw [prefixLog,prefixLog,h.screenTrace g pc sp space]
    have pos : (compared s).1.pc = (compared t).1.pc := by rw [p,q,pc]
    rw [samePayload _ _ f d pos]
  · obtain ⟨c,k,_⟩ := same
    simp only [prefixLog,screen,front,List.length_append,cost,n,Counts.reads,c,k,
      ne_eq,not_true_eq_false,if_false]
    rfl

#print axioms Entry.prefixTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
