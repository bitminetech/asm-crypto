import Proofs.BlsG1Add.RISCVStandardLeaf
import Proofs.BlsG1Add.RISCVStandardAddSub

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)

theorem add_stage {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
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

theorem sub_stage {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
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


theorem add_grants {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.add,output,a,b⟩ s)
    (windows : Windows (layout c.cpu) (poolRegion c.cpu .add) s.mem) :
    Crypto.BlsFpAdd.RISCV64.Standard.EntryGrants s := by
  have table : s.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset = (poolRegion c.cpu .add).base := by
    rw [atLeaf.pc]
    simp only [imageFor, Image.addr, Crypto.BlsG1Add.StandardImage.riscvAddDelta, poolRegion,
      Crypto.BlsFpAdd.StandardImage.riscvModulusOffset]
    bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    change (Crypto.RISCV64.Access.read (s.reg 10 + BitVec.ofNat 64 off) .double).permitted s.mem = true
    rw [atLeaf.left]; exact operand_reads windows a off aligned ((operand_extent (layout_valid c) a).2.1.symm ▸ fits)
  · intro off aligned fits
    change (Crypto.RISCV64.Access.read (s.reg 11 + BitVec.ofNat 64 off) .double).permitted s.mem = true
    rw [atLeaf.right]; exact operand_reads windows b off aligned ((operand_extent (layout_valid c) b).2.1.symm ▸ fits)
  · rw [table]; exact windows.table
  · intro off aligned fits
    change (Crypto.RISCV64.Access.write (s.reg 12 + BitVec.ofNat 64 off) .double).permitted s.mem = true
    rw [atLeaf.destination]; exact result_writes windows output off aligned fits

theorem sub_grants {base : Addr} (c : Invocation base) {output : Fin 15} {a b : Operand} {s : CPU}
    (atLeaf : AtLeaf c.cpu ⟨.sub,output,a,b⟩ s)
    (windows : Windows (layout c.cpu) (poolRegion c.cpu .sub) s.mem) :
    Crypto.BlsFpSub.RISCV64.Standard.EntryGrants s := by
  have table : s.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset = (poolRegion c.cpu .sub).base := by
    rw [atLeaf.pc]
    simp only [imageFor, Image.addr, Crypto.BlsG1Add.StandardImage.riscvSubDelta, poolRegion,
      Crypto.BlsFpSub.StandardImage.riscvModulusOffset]
    bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    change (Crypto.RISCV64.Access.read (s.reg 10 + BitVec.ofNat 64 off) .double).permitted s.mem = true
    rw [atLeaf.left]; exact operand_reads windows a off aligned ((operand_extent (layout_valid c) a).2.1.symm ▸ fits)
  · intro off aligned fits
    change (Crypto.RISCV64.Access.read (s.reg 11 + BitVec.ofNat 64 off) .double).permitted s.mem = true
    rw [atLeaf.right]; exact operand_reads windows b off aligned ((operand_extent (layout_valid c) b).2.1.symm ▸ fits)
  · rw [table]; exact windows.table
  · intro off aligned fits
    change (Crypto.RISCV64.Access.write (s.reg 12 + BitVec.ofNat 64 off) .double).permitted s.mem = true
    rw [atLeaf.destination]; exact result_writes windows output off aligned fits

end Crypto.BlsG1Add.Standard.RISCV64
