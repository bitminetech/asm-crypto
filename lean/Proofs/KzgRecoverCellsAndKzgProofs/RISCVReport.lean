import Proofs.KzgRecoverCellsAndKzgProofs.RISCVExitTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Gate (errorOps)
open Crypto.Kzg.BatchImages.RISCV64 (leave)
open Crypto.Kzg.BatchImages.RISCV64.Lengths (report)
open private Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.info from Proofs.KzgRecoverCellsAndKzgProofs.RISCVReject
variable {base : Address} {s t : CPU} {r : Route}

theorem reportSame (bad : r ≠ .proceed) (pc : s.pc = t.pc) :
    observations (errorOps r) s = observations (errorOps r) t := by
  cases r
  case proceed => exact (bad rfl).elim
  case many =>
    exact congrArg (fun p => [[Crypto.RISCV64.Access.fetch p 2],[Crypto.RISCV64.Access.fetch (p + 2) 2]]) pc
  all_goals exact congrArg (fun p => [[Crypto.RISCV64.Access.fetch p 2]]) pc

theorem exitSame (bad : r ≠ .proceed)
    (left : s.pc = base + Gate.offset r) (right : t.pc = base + Gate.offset r)
    (sp : s.reg 2 = t.reg 2) :
    exitLog r s = exitLog r t := by
  rw [exitLog,exitLog,reportSame bad (left.trans right.symm)]
  obtain ⟨a,_,b,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.info s base r bad left
  obtain ⟨d,_,e,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate.info t base r bad right
  have eq := ExitTrace.return_events (marked r s) (marked r t) (a.trans d.symm) (b.trans (sp.trans e.symm))
  rw [log,log] at eq
  rw [eq]

#print axioms reportSame
#print axioms exitSame
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
