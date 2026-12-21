import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

open Transform (Back)

variable {c : Context} {b : Step} {s t : CPU}

theorem Keep.trans {s t u : CPU} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (b : Step) (z : CPU)
    (ret : Back (Calls.entered (call b) c.base z) t)
    (eight : t.reg 8 = (Calls.entered (call b) c.base z).reg 8)
    (last : t.reg 27 = (Calls.entered (call b) c.base z).reg 27) :
    Keep z t := by
  obtain ⟨_,stack,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := ret
  simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put] at stack r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 eight last
  exact ⟨stack,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,last,eight⟩

theorem Ready.returned (h : Ready c b s) (ret : Back (launch c b s) t)
    (eight : t.reg 8 = (launch c b s).reg 8) (last : t.reg 27 = (launch c b s).reg 27) :
    t.pc = resume c b ∧ Keep s t := by
  have keep := (setup c b s h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.1,keep.trans ?_⟩
  unfold launch at ret eight last
  exact back_keep c b _ ret eight last

theorem Ready.stable (h : Ready c b s) :
    (launch c b s).mem.cells = s.mem.cells := by
  have mem := (setup c b s h.pc).2.1
  unfold launch
  exact congrArg Arm64.Memory.cells mem

#print axioms Keep.trans
#print axioms Ready.returned
#print axioms Ready.stable
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
