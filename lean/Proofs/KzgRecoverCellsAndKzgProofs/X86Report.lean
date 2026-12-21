import Proofs.KzgRecoverCellsAndKzgProofs.X86ExitTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Gate (errorOps)
open Crypto.Kzg.BatchImages.X86_64 (leave)
open Crypto.Kzg.BatchImages.X86_64.Lengths (report)
open private Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.info from Proofs.KzgRecoverCellsAndKzgProofs.X86Reject
variable {base : Address} {s t : Cpu} {r : Route}

theorem reportSame (bad : r ≠ .proceed) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    rangeEvents (errorOps r) s = rangeEvents (errorOps r) t := by
  cases r
  case proceed => exact (bad rfl).elim
  all_goals
    simp only [errorOps,Range.status,report,rangeEvents]
    try rw [step_mov_reg_imm .d .rax _ (show Live s from ls),
      step_mov_reg_imm .d .rax _ (show Live t from lt)]
    simp only [pc]
    rfl

theorem exitSame (bad : r ≠ .proceed)
    (left : s.rip = base + Gate.offset r) (right : t.rip = base + Gate.offset r)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) (target : canonical (base + 1339#64) = true) :
    exitLog r s = exitLog r t := by
  rw [exitLog,exitLog,reportSame bad (left.trans right.symm) ls lt]
  obtain ⟨a,_,b,_,live,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.info s base r bad left ls target
  obtain ⟨d,_,e,_,ok,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate.info t base r bad right lt target
  unfold marked
  rw [ExitTrace.return_events _ live,ExitTrace.return_events _ ok,a,d,b,e,sp]

#print axioms reportSame
#print axioms exitSame
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
