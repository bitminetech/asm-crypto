import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalFields

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
open Transform (Back)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {c : Context} {s t : CPU}

attribute [local irreducible] args launch

private theorem back_keep (c : Context) (z : CPU)
    (ret : Back (Calls.entered (call) c.base z) t) :
    Keep s z → Keep s t := by
  intro k
  obtain ⟨_,stack,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := ret
  simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put] at stack r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  obtain ⟨top,kr0,kr1,kr2,kr3,kr4,kr5,kr6,kr7,kr8,kr9⟩ := k
  exact ⟨stack.trans top,r0.trans kr0,r1.trans kr1,r2.trans kr2,r3.trans kr3,
    r4.trans kr4,r5.trans kr5,r6.trans kr6,r7.trans kr7,r8.trans kr8,r9.trans kr9⟩

theorem Ready.returned (h : Ready c s) (ret : Back (launch c s) t) :
    t.pc = resume c ∧ Keep s t := by
  have keep := (setup c s h.pc).1
  refine ⟨ret.pc.trans h.fields.2.2.2.2.1,?_⟩
  unfold launch at ret
  exact back_keep c _ ret keep

private theorem sameMemory (op : CellRoutine.Call) (c : Context) (x y z : CPU)
    (step : y = Calls.entered op c.base z) (mem : z.mem = x.mem) :
    y.mem.cells = x.mem.cells := by
  subst y
  simp only [Calls.entered,CPU.put,mem]

theorem Ready.stable (h : Ready c s) :
    (launch c s).mem.cells = s.mem.cells :=
  sameMemory call c s (launch c s) (args c s) (launch.eq_def c s) (setup c s h.pc).2.1

#print axioms Ready.returned
#print axioms Ready.stable
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
