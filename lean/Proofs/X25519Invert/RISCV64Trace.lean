import Proofs.X25519Invert.RISCV64Invocation
import Proofs.X25519Invert.RISCV64Native
import Proofs.X25519Invert.RISCV64PublicBoundary

namespace Crypto.X25519.Invert.RISCV64

set_option maxRecDepth 16384

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

theorem Invocation.beginning {base : Addr} (call : Invocation base) :
    LinkedReplay base call.cpu
      (observations save call.cpu ++ observations initializeBody (execute save call.cpu)) (entryHead call.cpu) ∧
    (entryHead call.cpu).pc = base + 0x2e#64 ∧
    (entryHead call.cpu).reg 18#5 = 254#64 ∧
    (entryHead call.cpu).reg 2#5 = call.cpu.reg 2#5 - 176#64 ∧
    (entryHead call.cpu).reg 9#5 = call.cpu.reg 11#5 ∧
    (entryHead call.cpu).reg 19#5 = call.cpu.reg 10#5 ∧ StackGrants (entryHead call.cpu) := by
  let s := call.cpu
  let before := execute save s
  have rights := call.code_rights
  have pc : s.pc = Routine.invert.address base + BitVec.ofNat 64 0 := by
    simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using call.pc
  have savePath := fragment_replay boundary_decodes.1 pc call.code (rights.permits .invert)
    (entry_save_grants s call.regions)
  obtain ⟨pc0, sp0, _, registers⟩ := saved_effect s
  have position : before.pc = Routine.invert.address base + BitVec.ofNat 64 0x1c := by
    simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofNat 64 0x1c = 28#64 from rfl] using pc0.trans (congrArg (· + 28#64) call.pc)
  have copyPath := fragment_replay boundary_decodes.2.1 position (savePath.keeps_code call.code)
    ((savePath.keeps_code_rights rights).permits .invert) (initialize_grants s call.regions)
  obtain ⟨_, stack, dest, input, count, pc1⟩ := initialization_effect before
  have entry : (entryHead s).pc = base + 0x2e#64 := by
    change (execute initializeBody before).pc = _
    rw [pc1, position, Routine.address, Routine.offset, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨savePath.append copyPath, entry, count, stack.trans sp0, dest.trans (registers _ (by decide)),
    input.trans (registers _ (by decide)), entry_grants s call.regions⟩

private theorem pair_registers {s t : CPU} {first second : Reg}
    (pc : s.pc = t.pc) (one : s.reg first = t.reg first) (two : s.reg second = t.reg second) :
    PublicFlow [first, second] s t := by
  refine ⟨pc, ?_⟩
  intro reg included
  simp only [List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl
  · exact one
  · exact two

theorem Invocation.observes_public {base : Addr} (a b : Invocation base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] a.cpu b.cpu) :
    boundaryEvents a.cpu = boundaryEvents b.cpu := by
  obtain ⟨prefixA, pcA, countA, spA, destA, srcA, grantsA⟩ := a.beginning
  obtain ⟨prefixB, pcB, countB, spB, destB, srcB, grantsB⟩ := b.beginning
  have stack := same.regs 2#5 (by decide)
  have source := srcA.trans ((same.regs 10#5 (by decide)).trans srcB.symm)
  have result := same.regs 11#5 (by decide)
  have headSP := spA.trans ((congrArg (· - 176#64) stack).trans spB.symm)
  have codeA := prefixA.keeps_code a.code
  have codeB := prefixB.keeps_code b.code
  have rightsA := prefixA.keeps_code_rights a.code_rights
  have rightsB := prefixB.keeps_code_rights b.code_rights
  have tableA := prefixA.keeps_table a.table
  have tableB := prefixB.keeps_table b.table
  have loop := loop_public _ _ 254 (by decide) pcA pcB countA countB headSP source codeA codeB rightsA rightsB
    tableA tableB a.aligned grantsA grantsB
  obtain ⟨_, endA, _, frameA⟩ := loop_execution _ 254 (by decide) pcA countA codeA rightsA tableA a.aligned grantsA
  obtain ⟨_, endB, _, frameB⟩ := loop_execution _ 254 (by decide) pcB countB codeB rightsB tableB b.aligned grantsB
  have doneSP := frameA.stack.trans (headSP.trans frameB.stack.symm)
  have doneDst := frameA.destination.trans (destA.trans (result.trans (destB.symm.trans frameB.destination.symm)))
  have endStackA := frameA.stack.trans spA
  have endStackB := frameB.stack.trans spB
  have endDstA := frameA.destination.trans destA
  have endDstB := frameB.destination.trans destB
  have outA := finish_effect (bodyEnd a.cpu) (output_separation a.cpu (bodyEnd a.cpu) a.regions endStackA endDstA)
  have outB := finish_effect (bodyEnd b.cpu) (output_separation b.cpu (bodyEnd b.cpu) b.regions endStackB endDstB)
  have samePC : (bodyEnd a.cpu).pc = (bodyEnd b.cpu).pc := endA.trans endB.symm
  have finishFlow : PublicFlow [2#5, 9#5] (bodyEnd a.cpu) (bodyEnd b.cpu) := pair_registers samePC doneSP doneDst
  have retPC := outA.2.2.1.trans ((congrArg (· + 24#64) samePC).trans outB.2.2.1.symm)
  have retSP := outA.2.1.trans (doneSP.trans outB.2.1.symm)
  have restoreFlow : PublicFlow [2#5] (execute finish (bodyEnd a.cpu)) (execute finish (bodyEnd b.cpu)) :=
    ⟨retPC, fun reg inside => by simp only [List.mem_singleton] at inside; subst reg; exact retSP⟩
  unfold boundaryEvents
  rw [entry_public same, loop, finish_public finishFlow, restore_public restoreFlow]

private theorem observations_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

private theorem multiplication_count (ops : List NativeOp) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.Poly1305.RISCV64.observations, List.length_cons, ih]

private theorem call_count (site : CallSite) (s : CPU) : (site.events s).length ≤ 242 := by
  unfold CallSite.events
  simp only [List.length_append, List.length_singleton, observations_count, multiplication_count]
  cases site <;> decide +kernel

private theorem round_count (s : CPU) (i : Fin 255) : (roundEvents s i).length ≤ 496 := by
  unfold roundEvents afterProductsEvents afterSquareEvents
  cases bit : exponent.testBit i.val <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, List.length_append,
      List.length_nil, observations_count]
  all_goals
    have one := call_count .square s
    have two := call_count .multiply (afterSquare s)
    have table : tableCode.length = 9 := by decide +kernel
    have latch : latchCode.length = 2 := by decide +kernel
    have retain : retainSquare.length = 8 := by decide +kernel
    simp only [table, latch, retain, List.length_singleton]
    omega

private theorem loop_count (n : Nat) (fits : n < 255) (s : CPU) :
    (loopEvents n fits s).length ≤ 496 * (n + 1) := by
  induction n generalizing s with
  | zero => exact round_count s ⟨0, fits⟩
  | succ n ih =>
    rw [loopEvents, List.length_append]
    have one := round_count s ⟨n + 1, fits⟩
    have rest := ih (by omega) (runRound s ⟨n + 1, fits⟩)
    omega

theorem boundary_count (s : CPU) : (boundaryEvents s).length ≤ 127000 := by
  unfold boundaryEvents
  simp only [List.length_append, observations_count]
  have count := loop_count 254 (by decide) (entryHead s)
  have before : save.length = 14 := by decide +kernel
  have initialCount : initializeBody.length = 8 := by decide +kernel
  have after : finish.length = 8 := by decide +kernel
  have back : restore.length = 15 := by decide +kernel
  omega

end Crypto.X25519.Invert.RISCV64
