import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchTrace
import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block

open Crypto.RISCV64 (CPU Instruction Width Branch)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Blocks (Context Installed Path)
open Crypto.AES128CTR.RISCV64 (observations)

structure At (c : Context) (p : Part) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p)
  image : Installed c s
  grants : Grants c p s

variable {c : Context} {p : Part} {s t : CPU}

def events (p : Part) (s : CPU) := accesses s p

theorem At.path (h : At c p s) : Path c s (events p s) (out p s) := by
  have g := replay p s h.pc h.image h.grants
  rw [trace p s] at g
  exact g

def Same (s t : CPU) : Part → Prop
  | .fetch | .insert => slot s = slot t
  | .publish => destination s = destination t
  | _ => True

theorem At.paired (h : At c p s) (g : At c p t)
    (sp : s.reg 2 = t.reg 2) (same : Same s t p) :
    ∃ log, Path c s log (out p s) ∧ Path c t log (out p t) ∧ log.length = (ops p).length := by
  have pc := h.pc.trans g.pc.symm
  have eq : events p s = events p t := by
    cases p <;> simp only [Same] at same <;>
      simp only [events,accesses,addr,pc,sp,same]
  exact ⟨_,h.path,eq.symm ▸ g.path,by cases p <;> rfl⟩

#print axioms At.path
#print axioms At.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search.Block
