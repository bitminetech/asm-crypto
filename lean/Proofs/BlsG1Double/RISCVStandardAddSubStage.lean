import Proofs.BlsG1Double.RISCVStandardLeaf
import Proofs.BlsG1Double.RISCVStandardAddSub

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)

theorem add_stage {base : Addr} (c : Invocation base) {output : Fin 10} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.add,output,a,b⟩ s) (placed : Placed c.cpu s)
    (constant : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset) = modulusWords)
    (left : operandValue (layout c.cpu) s.mem a < modulus)
    (right : operandValue (layout c.cpu) s.mem b < modulus)
    (allowed : Crypto.BlsFpAdd.RISCV64.Standard.EntryGrants s) :
    let code := Crypto.BlsFpAdd.RISCV64.Standard.fullCode
    let out := runDecoded code s
    Path c.cpu s (observations code s) out ∧ StageEffect (layout c.cpu) ⟨.add,output,a,b⟩ s.mem out.mem ∧
      out.pc = s.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = 0#64 := by
  have read_eq (m : Crypto.RISCV64.Memory) (p : Addr) : readLimbs m p = readWords m p := by unfold readWords; rfl
  have leftReduced : (readLimbs s.mem (s.reg 10)).value < modulus := by rw [atLeaf.left, read_eq]; exact left
  have rightReduced : (readLimbs s.mem (s.reg 11)).value < modulus := by rw [atLeaf.right, read_eq]; exact right
  obtain ⟨path, mem, ret, stack, zero⟩ := execute_add placed atLeaf.pc constant leftReduced rightReduced allowed
  let x := readLimbs s.mem (s.reg 10)
  let y := readLimbs s.mem (s.reg 11)
  let words := Crypto.BlsFpAdd.addResidues x y
  have repr : words.value = Crypto.BlsFpAdd.reference x.bytes y.bytes :=
    Crypto.BlsFpAdd.residues_reference x y leftReduced rightReduced
  have numeric : words.value = Operation.residue .add (operandValue (layout c.cpu) s.mem a)
      (operandValue (layout c.cpu) s.mem b) := by
    rw [repr, Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words]
    dsimp only [x,y]
    rw [atLeaf.left,atLeaf.right,read_eq,read_eq]
    rfl
  exact ⟨path, leaf_result (layout_valid c) atLeaf.destination mem (fun _ _ => rfl) numeric, ret, stack, zero⟩

theorem sub_stage {base : Addr} (c : Invocation base) {output : Fin 10} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.sub,output,a,b⟩ s) (placed : Placed c.cpu s)
    (constant : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords)
    (left : operandValue (layout c.cpu) s.mem a < modulus)
    (right : operandValue (layout c.cpu) s.mem b < modulus)
    (allowed : Crypto.BlsFpSub.RISCV64.Standard.EntryGrants s) :
    let code := Crypto.BlsFpSub.RISCV64.Standard.fullCode
    let out := runDecoded code s
    Path c.cpu s (observations code s) out ∧ StageEffect (layout c.cpu) ⟨.sub,output,a,b⟩ s.mem out.mem ∧
      out.pc = s.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = 0#64 := by
  have read_eq (m : Crypto.RISCV64.Memory) (p : Addr) : readLimbs m p = readWords m p := by unfold readWords; rfl
  have leftReduced : (readLimbs s.mem (s.reg 10)).value < modulus := by rw [atLeaf.left, read_eq]; exact left
  have rightReduced : (readLimbs s.mem (s.reg 11)).value < modulus := by rw [atLeaf.right, read_eq]; exact right
  obtain ⟨path, mem, ret, stack, zero⟩ := execute_subtract placed atLeaf.pc constant allowed
  let x := readLimbs s.mem (s.reg 10)
  let y := readLimbs s.mem (s.reg 11)
  let words := Crypto.BlsFpSub.subtractResidues x y
  have repr : words.value = Crypto.BlsFpSub.reference x.bytes y.bytes :=
    Crypto.BlsFpSub.residues_reference x y leftReduced rightReduced
  have numeric : words.value = Operation.residue .sub (operandValue (layout c.cpu) s.mem a)
      (operandValue (layout c.cpu) s.mem b) := by
    rw [repr, Crypto.BlsFpSub.reference, ofLE_words, ofLE_words]
    dsimp only [x,y]
    rw [atLeaf.left,atLeaf.right,read_eq,read_eq]
    rfl
  exact ⟨path, leaf_result (layout_valid c) atLeaf.destination mem (fun _ _ => rfl) numeric, ret, stack, zero⟩

end Crypto.BlsG1Double.Standard.RISCV64
