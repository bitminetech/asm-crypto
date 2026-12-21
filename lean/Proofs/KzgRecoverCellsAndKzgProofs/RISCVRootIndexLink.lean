import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDescendSafe
import Proofs.KzgTrustedSetupOfBytes.RISCVRevRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.RootIndex

open Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed)
open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

theorem linked :
    Placed.checkFragment .recover 444 (reverseCheck.map Blocks.lower) = true ∧
    Placed.checkFragment .recover 446 (reverseBody.map Blocks.lower) = true := by
  decide +kernel

theorem rev_check_linked {c : Context} (s : CPU)
    (pc : s.pc = c.base + 444#64) (h : Installed c s) :
    Blocks.Path c s (checkLog s.pc) (revCheck s) := by
  let ops := reverseCheck.map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = checkLog s.pc := by
    rw [← (reverse_events s).2.1]
    rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace,checkLog] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl; simp at hit
  have path := Placed.fragment_replay (off := 444) (ops := ops) linked.1 pc h.1 h.2 data
  rw [Blocks.log,Crypto.AES128CTR.RISCV64.run_core,(reverse_events s).2.1] at path
  rw [← rev_check]
  exact path

theorem rev_body_linked {c : Context} (s : CPU)
    (pc : s.pc = c.base + 446#64) (h : Installed c s) :
    Blocks.Path c s (bodyLog s.pc) (revBody s) := by
  let ops := reverseBody.map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = bodyLog s.pc := by
    rw [← (reverse_events s).2.2]
    rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace,bodyLog] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hit
  have path := Placed.fragment_replay (off := 446) (ops := ops) linked.2 pc h.1 h.2 data
  rw [Blocks.log,Crypto.AES128CTR.RISCV64.run_core,(reverse_events s).2.2] at path
  rw [← rev_body]
  exact path

#print axioms linked
#print axioms rev_check_linked
#print axioms rev_body_linked

end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.RootIndex
