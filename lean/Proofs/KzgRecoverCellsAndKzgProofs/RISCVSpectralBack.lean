import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
open Transform (Back)
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {b : Step} {s t : CPU}

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (b : Step) (z : CPU)
    (ret : Back (Calls.entered (call b) c.base z) t) :
    Keep b s z → Keep b s t := by
  intro k
  obtain ⟨_,stack,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := ret
  simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put] at stack r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  obtain ⟨top,kr0,kr1,kr2,kr3,kr4,kr5,kr6,kr7,kr8,kr9⟩ := k
  exact ⟨stack.trans top,r0.trans kr0,r1.trans kr1,r2.trans kr2,r3.trans kr3,
    r4.trans kr4,r5.trans kr5,r6.trans kr6,r7.trans kr7,r8.trans kr8,r9.trans kr9⟩

theorem Ready.returned (h : Ready c b s) (ret : Back (launch c b s) t) :
    t.pc = resume c b ∧ Keep b s t := by
  have keep := (setup c b s h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.2.1,?_⟩
  unfold launch at ret
  exact back_keep c b _ ret keep

theorem Ready.stable (h : Ready c b s) :
    (launch c b s).mem.cells = s.mem.cells := by
  have mem := (setup c b s h.pc).2.1
  unfold launch
  exact congrArg Arm64.Memory.cells mem

#print axioms Ready.returned
#print axioms Ready.stable
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
