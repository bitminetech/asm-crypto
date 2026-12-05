import Proofs.KzgFrInverse.RISCVInitialized
import Proofs.KzgFrInverse.RISCVCopyPath

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)

set_option maxRecDepth 8192 in
theorem setup_checked :
    checkFragment .power 0x1c saveAndCopyCursors = true ∧
      checkFragment .power 0x3a literalAndCopyCursors = true ∧
      checkFragment .power 0x5c [initialBit] = true := by decide +kernel

structure InitialGrants (base : Addr) (s : CPU) : Prop where
  source : ∀ i : Fin 4, (Access.read (s.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  copy : ∀ i : Fin 4, (Access.write (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  one : ∀ i : Fin 4, (Access.read (powerBase base + BitVec.ofNat 64 riscvOneOffset + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  accumulator : ∀ i : Fin 4, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true

def setupEvents (s : CPU) : List (List Access) :=
  ((observations saveAndCopyCursors s ++ copyEvents 4 (firstCursors s)) ++
    (observations literalAndCopyCursors (baseCopied s) ++ copyEvents 4 (oneCursors s))) ++
      observations [initialBit] (oneCopied s)

set_option maxRecDepth 8192 in
theorem initialize_path {base : Addr} {s : CPU} (pc : s.pc = powerBase base + 0x1c#64)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (grants : InitialGrants base s) :
    LinkedReplay base s (setupEvents s) (initialized s) := by
  have bare : DataGrants saveAndCopyCursors s := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  have firstPath := fragment_replay setup_checked.1 pc code exec bare
  obtain ⟨inputPC, _, _, _, input, target, count, _⟩ := input_copy_cursors s
  have atInput : (firstCursors s).pc = powerBase base + BitVec.ofNat 64 CopySite.input.offset := by
    rw [show (firstCursors s).pc = _ from inputPC, pc, BitVec.add_assoc]
    rfl
  have readInput (i : Nat) (valid : i < 4) :
      (Access.read ((firstCursors s).reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (firstCursors s).mem = true := by
    rw [show (firstCursors s).reg 29#5 = _ from input]
    exact firstPath.keeps_access _ (grants.source ⟨i, valid⟩)
  have writeInput (i : Nat) (valid : i < 4) :
      (Access.write ((firstCursors s).reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (firstCursors s).mem = true := by
    rw [show (firstCursors s).reg 30#5 = _ from target]
    exact firstPath.keeps_access _ (grants.copy ⟨i, valid⟩)
  have copied := CopySite.input.iterations atInput count (by decide) (firstPath.keeps_code code) (firstPath.keeps_exec exec) readInput writeInput
  have copiedPath := firstPath.append copied
  obtain ⟨nextPC, nextSP, _, _⟩ := first_copy_end s
  have atOne : (baseCopied s).pc = powerBase base + 0x3a#64 := by
    rw [nextPC, pc, BitVec.add_assoc]
    rfl
  have withoutData : DataGrants literalAndCopyCursors (baseCopied s) := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  have oneSetup := fragment_replay setup_checked.2.1 atOne (copiedPath.keeps_code code) (copiedPath.keeps_exec exec) withoutData
  have prefixOne := copiedPath.append oneSetup
  obtain ⟨onePC, _, _, _, one, acc, countOne, _⟩ := literal_copy_cursors (baseCopied s) atOne
  have atOneCopy : (oneCursors s).pc = powerBase base + BitVec.ofNat 64 CopySite.one.offset := onePC
  have readOne (i : Nat) (valid : i < 4) :
      (Access.read ((oneCursors s).reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (oneCursors s).mem = true := by
    rw [show (oneCursors s).reg 29#5 = _ from one]
    exact prefixOne.keeps_access _ (grants.one ⟨i, valid⟩)
  have writeOne (i : Nat) (valid : i < 4) :
      (Access.write ((oneCursors s).reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (oneCursors s).mem = true := by
    rw [show (oneCursors s).reg 30#5 = s.reg 2#5 from acc.trans nextSP]
    exact prefixOne.keeps_access _ (grants.accumulator ⟨i, valid⟩)
  have big := CopySite.one.iterations atOneCopy countOne (by decide) (prefixOne.keeps_code code) (prefixOne.keeps_exec exec) readOne writeOne
  have finished := prefixOne.append big
  have oneFinished : (oneCopied s).pc = powerBase base + 0x5c#64 := by
    have ended := (copy_iterations_reach (n := 4) (oneCursors s) (by decide) (by decide) countOne).1
    change (copyIterations 4 (oneCursors s)).pc = _
    rw [ended, atOneCopy, BitVec.add_assoc]
    rfl
  have index := fragment_replay setup_checked.2.2 oneFinished (finished.keeps_code code) (finished.keeps_exec exec) ⟨rfl, trivial⟩
  have basics := copiedPath.append (oneSetup.append big)
  exact basics.append index

end Crypto.Kzg.FrInverse.RISCV64
