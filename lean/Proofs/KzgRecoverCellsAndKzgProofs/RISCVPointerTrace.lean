import Proofs.KzgRecoverCellsAndKzgProofs.RISCVLaunch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op observations flow_fragment PublicFlow)

variable {l : Layout} {v : Input} {s t : CPU}


attribute [local irreducible] screened

theorem Launch.log {c : Context} (d : Launch c l v s) (e : Launch c l v t)
    (sp : s.reg 2 = t.reg 2) : pointerLog s = pointerLog t := by
  have pos := d.screen.2.trans e.screen.2.symm
  have stk : stack s = stack t := by simp only [stack,sp]
  have eq : bank (screened s) = bank (screened t) := by
    rw [d.args.1,e.args.1,workArgs,workArgs,initial,initial,stk]
  have i : (screened s).reg 18 = (screened t).reg 18 := congrArg Registers.indices eq
  have j : (screened s).reg 19 = (screened t).reg 19 := congrArg Registers.cells eq
  have ready : PublicFlow [18#5,19#5] (screened s) (screened t) := by
    refine ⟨pos,?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact i
    · exact j
  exact (flow_fragment (ops := code .pointers) (after := []) (by decide +kernel) ready).1

#print axioms Launch.log
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
