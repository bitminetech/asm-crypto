import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStart
import Proofs.KzgBatchImages.RISCVTrace
import Proofs.Poly1305.RISCV64BlocksTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations execute PublicFlow flow_fragment)
open Crypto.Kzg.BatchImages.RISCV64 (startCode start_effect)

variable {l : Layout} {v : Input} {s t : CPU}

theorem Entry.startTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (startCode .recover) s = observations (startCode .recover) t := by
  have ptr := h.indices.trans g.indices.symm
  have ready : PublicFlow [0#5,2#5,11#5] s t := by
    refine ⟨pc,?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · rfl
    · exact sp
    · exact ptr
  exact (flow_fragment (ops := startCode .recover) (after := []) (by decide +kernel) ready).1

#print axioms Entry.startTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
