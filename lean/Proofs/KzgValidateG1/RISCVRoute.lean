import Proofs.KzgValidateG1.RISCVWrapperPlans

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes tailValue)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Poly1305.RISCV64 (savedBase)
instance decideInfinity (bytes : BlsFpNeg.FieldElement) : Decidable (isInfinity bytes) := by
  unfold isInfinity
  infer_instance

theorem ScanFrame.trans {a b c : CPU} (ab : ScanFrame a b) (bc : ScanFrame b c) : ScanFrame a c :=
  ⟨bc.input.trans ab.input, bc.output.trans ab.output, bc.stack.trans ab.stack,
    bc.globalPointer.trans ab.globalPointer, bc.threadPointer.trans ab.threadPointer, bc.memory.trans ab.memory⟩

def firstIsFlag (s : CPU) : Prop := s.mem.read8 (s.reg 10#5) = 192#8
instance (s : CPU) : Decidable (firstIsFlag s) := inferInstanceAs (Decidable (_ = _))

def routeTrace (base : Addr) (s : CPU) : List Event :=
  spillTrace base (savedBase s) ++ headTrace base (s.reg 10#5) ++
    (if firstIsFlag s then tailTrace base (s.reg 10#5) else [])

theorem scan_sees_input {base : Addr} {s t : CPU} {es : List Event} (r : Resources base s)
    (plan : Plan base (scopeAt base s) s es t) (src : t.reg 9#5 = s.reg 10#5) :
    readMemoryBytes t.mem (t.reg 9#5) = callerBytes s := by
  apply Vector.ext
  intro j bound
  have byte := caller_region_contains_offset (callerInput s) r.inputValid j bound
  have held : (scopeAt base s).shared (s.reg 10#5 + BitVec.ofNat 64 j) :=
    .inr (.inr (.inr (.inr byte)))
  have fixed := plan.frame _ (fun wrote => r.separated _ wrote held)
  simp only [callerBytes, readMemoryBytes, Vector.getElem_ofFn, src]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ fixed)

theorem first_byte_same {s t : CPU} (same : readMemoryBytes t.mem (t.reg 9#5) = callerBytes s) :
    t.mem.read8 (t.reg 9#5) = s.mem.read8 (s.reg 10#5) := by
  have first := congrArg (fun v : Vector UInt8 48 => v[0]) same
  simpa only [callerBytes, readMemoryBytes, Vector.getElem_ofFn, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
    ← UInt8.toBitVec_inj] using first

theorem route_plan {base : Addr} {s : CPU} (r : Resources base s) (entry : s.pc = base) :
    ∃ t, Plan base (scopeAt base s) s (routeTrace base s) t ∧
      ScanFrame (runDecoded capture s) t ∧
      t.pc = base + (if isInfinity (callerBytes s) then 108#64 else 228#64) := by
  let cap := runDecoded capture s
  have capFacts : Captured s cap := capture_effect s
  have spilled := spill_plan r entry
  have capPC : cap.pc = base + 32#64 := capFacts.pc.trans (by rw [entry])
  have head := header_plan (r.ready.planned spilled) capPC capFacts.input
  let checked := run header cap
  have headFacts := headerEffect cap
  change ScanFrame cap checked ∧ checked.pc = _ at headFacts
  have input := scan_sees_input r spilled capFacts.input
  have flag := first_byte_same input
  have isInf : isInfinity (callerBytes s) ↔ firstIsFlag s ∧ tailValue cap.mem (cap.reg 9#5) = 0 := by
    rw [← input, isInfinity_memory, flag]
    rfl
  have runSoFar := spilled.append head
  by_cases first : firstIsFlag s
  · have headPC : checked.pc = base + 44#64 := by
      have yes : cap.mem.read8 (cap.reg 9#5) = 192#8 := flag.trans first
      rw [headFacts.2, if_pos yes, capPC, BitVec.add_assoc]
      rfl
    have scan := tail_plan (r.ready.planned runSoFar) headPC (headFacts.1.input.trans capFacts.input)
    have facts := tail_block_effect (t := checked)
    refine ⟨run tailBlock checked, ?_, headFacts.1.trans facts.1, ?_⟩
    · simpa only [routeTrace, if_pos first] using runSoFar.append scan
    · rw [facts.2, headFacts.1.memory, headFacts.1.input, headPC]
      by_cases h : tailValue cap.mem (cap.reg 9#5) = 0
      · have yes := isInf.mpr ⟨first,h⟩
        rw [if_pos h, if_pos yes, BitVec.add_assoc]
        rfl
      · have no : ¬isInfinity (callerBytes s) := fun h' => h (isInf.mp h').2
        rw [if_neg h, if_neg no, BitVec.add_assoc]
        rfl
  · have no : ¬isInfinity (callerBytes s) := fun h' => first (isInf.mp h').1
    have noFlag : cap.mem.read8 (cap.reg 9#5) ≠ 192#8 := fun h => first (flag.symm.trans h)
    refine ⟨checked, ?_, headFacts.1, ?_⟩
    · simpa only [routeTrace, if_neg first, List.append_nil] using runSoFar
    · rw [headFacts.2, if_neg noFlag, capPC, if_neg no, BitVec.add_assoc]
      rfl

#print axioms route_plan

end Crypto.KzgValidateG1.RISCV64
