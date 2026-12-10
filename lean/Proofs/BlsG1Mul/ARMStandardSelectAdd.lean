import Proofs.BlsG1Mul.ARMStandardSelectionPreserve
import Proofs.BlsG1Mul.ARMStandardGroupSteps

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

theorem select_add {base : Word} {s : State} {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = base + 236#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (work : Workspace s) (doubleCode : DoubleCode base s) (addCode : AddCode base s)
    (res : SelectionResources s) (current : pointValue s.mem (s.sp+288#64) = coordinates acc)
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (infinity : pointValue s.mem (s.sp+144#64) = coordinates (G1.zero : G1 Fp)) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem s.sp = coordinates (acc.add (if scalarBit s i then p else G1.zero)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered (chosen s)) out ∧
      Selection s (chosen s) i ∧ Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧
      ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨read, access, apart⟩ := selection_grants s i work res
  obtain ⟨path, sel, accValue, tempValue, selected, workNext, doubleNext, addNext, frame⟩ :=
    chosen_ready i pc loaded live counter read access apart work doubleCode addCode
  have nextPC : (chosen s).pc = base + 292#64 := by
    rw [sel.pc, pc, BitVec.add_assoc]; rfl
  have left : pointValue (chosen s).mem ((chosen s).sp+288#64) = coordinates acc := by
    rw [sel.stack, tempValue]; exact current
  have right : pointValue (chosen s).mem ((chosen s).sp+144#64) =
      coordinates (if scalarBit s i then p else G1.zero) := by
    rw [sel.stack, selected, original, infinity]
    cases scalarBit s i <;> rfl
  obtain ⟨out, events, child, value, returned, workOut, doubleOut, addOut, after⟩ :=
    add_group nextPC (path.keeps_code loaded) (sel.status.trans live) doubleNext addNext workNext left right
  have held (a : Word) (away : ¬(activeStack s).Contains a) : out.mem.cells a = s.mem.cells a := by
    have region : activeStack (chosen s) = activeStack s := by simp [activeStack, sel.stack]
    exact (after a (by rwa [region])).trans (frame a away)
  refine ⟨out,chosenEvents s ++ events,path.append child,?_,returned,sel,workOut,doubleOut,addOut,held⟩
  simpa only [sel.stack] using value

#print axioms select_add
end Crypto.BlsG1Mul.ARM64.Standard
