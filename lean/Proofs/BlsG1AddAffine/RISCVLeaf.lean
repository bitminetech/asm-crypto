import Proofs.BlsG1AddAffine.RISCVStageWindows
import Proofs.BlsG1AddAffine.RISCVAddSub
import Proofs.BlsG1AddAffine.RISCVMontgomery
import Proofs.BlsFp2Mul.RISCVScalarRegisters

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.BlsG1Double (Operation)
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (Words modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Mul (FieldWrite fieldValue)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

attribute [local irreducible] runDecoded readWords Crypto.BlsFpNeg.Words.value Crypto.Poly1305.RISCV64.execute

def imageFor : Operation → Image
  | .add => .addition
  | .sub => .subtract
  | .mul => .montgomery

def leafCode : Operation → List Op
  | .add => Crypto.BlsFpAdd.RISCV64.code
  | .sub => Crypto.BlsFpSub.RISCV64.code
  | .mul => montgomeryCode

structure AtLeaf (initial : CPU) (stage : Stage) (s : CPU) : Prop where
  pc : s.pc = (imageFor stage.operation).addr initial
  destination : s.reg 10 = (workSlot (layout initial) stage.output).base
  left : s.reg 11 = (stage.left.region (layout initial)).base
  right : s.reg 12 = (stage.right.region (layout initial)).base
  stack : s.reg 2 = (layout initial).work

structure Pool (start s : CPU) : Prop where
  words : readLimbs s.mem (poolRegion start).base = modulusWords
  inverse : s.mem.read64 ((poolRegion start).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem leaf_result {l : Layout} {stage : Stage} {s out : CPU} {backing : Crypto.RISCV64.Memory} {answer : Words}
    (valid : l.Valid) (dst : s.reg 10 = (workSlot l stage.output).base)
    (memory : out.mem = writeWords backing (s.reg 10) answer)
    (frame : ∀ p, ¬l.spill.Contains p → backing.cells p = s.mem.cells p)
    (value : answer.value = stage.operation.residue (operandValue l s.mem stage.left) (operandValue l s.mem stage.right)) :
    StageEffect l stage s.mem out.mem := by
  rw [dst] at memory
  have stores : FieldWrite backing out.mem (workSlot l stage.output).base answer := by
    rw [memory]
    exact FieldWrite.of_store _ _ _ (workSlot_valid valid _)
  refine ⟨?_,fun p noSpill noResult => (stores.outside p noResult).trans (frame p noSpill)⟩
  unfold temporaryValue fieldValue
  rw [stores.result]
  exact value

theorem operand_extent {l : Layout} (valid : l.Valid) (operand : Operand) :
    (operand.region l).Valid ∧ (operand.region l).bytes = 48 ∧ l.spill.Disjoint (operand.region l) := by
  cases operand with
  | first i =>
    exact ⟨inputSlot_valid valid false i,rfl,fun p h => valid.spillInput false p ⟨h.1,inputSlot_inside valid false i p h.2⟩⟩
  | second i =>
    exact ⟨inputSlot_valid valid true i,rfl,fun p h => valid.spillInput true p ⟨h.1,inputSlot_inside valid true i p h.2⟩⟩
  | temporary i =>
    exact ⟨workSlot_valid valid i,rfl,fun p h => valid.spillWork p ⟨h.1,workSlot_inside valid i p h.2⟩⟩

theorem operand_alias {l : Layout} (valid : l.Valid) (output : Fin 13) (operand : Operand) :
    (workSlot l output).base = (operand.region l).base ∨ (workSlot l output).Disjoint (operand.region l) := by
  cases operand with
  | first i =>
    exact .inr (fun p h => valid.inputWork false p ⟨inputSlot_inside valid false i p h.2,workSlot_inside valid output p h.1⟩)
  | second i =>
    exact .inr (fun p h => valid.inputWork true p ⟨inputSlot_inside valid true i p h.2,workSlot_inside valid output p h.1⟩)
  | temporary i =>
    by_cases same : output = i
    · exact .inl (by rw [same]; rfl)
    · exact .inr (workSlots_disjoint valid output i same)

theorem child_pipeline {base : Addr} (c : Invocation base) {stage : Stage} {s : CPU}
    (atLeaf : AtLeaf c.cpu stage s) (placed : Placed c.cpu s)
    (windows : Windows (layout c.cpu) (poolRegion c.cpu) s.mem)
    (pool : Pool c.cpu s)
    (canA : operandValue (layout c.cpu) s.mem stage.left < modulus)
    (canB : operandValue (layout c.cpu) s.mem stage.right < modulus) :
    let out := runDecoded (leafCode stage.operation) s
    Path c.cpu s (observations (leafCode stage.operation) s) out ∧
      StageEffect (layout c.cpu) stage s.mem out.mem ∧
      out.reg 9 = s.reg 9 ∧ out.reg 18 = s.reg 18 ∧ out.reg 19 = s.reg 19 ∧ out.reg 2 = s.reg 2 ∧
      out.pc = s.reg 1 &&& 18446744073709551614#64 := by
  have valid := layout_valid c
  have left (i : Nat) (align : i % 8 = 0) (fits : i+8 ≤ 48) :
      (Crypto.RISCV64.Access.read (s.reg 11+BitVec.ofNat 64 i) .double).permitted s.mem = true := by
    rw [atLeaf.left]
    exact operand_reads windows stage.left i align ((operand_extent valid _).2.1.symm ▸ fits)
  have right (i : Nat) (align : i % 8 = 0) (fits : i+8 ≤ 48) :
      (Crypto.RISCV64.Access.read (s.reg 12+BitVec.ofNat 64 i) .double).permitted s.mem = true := by
    rw [atLeaf.right]
    exact operand_reads windows stage.right i align ((operand_extent valid _).2.1.symm ▸ fits)
  have store (i : Nat) (align : i % 8 = 0) (fits : i+8 ≤ 48) :
      (Crypto.RISCV64.Access.write (s.reg 10+BitVec.ofNat 64 i) .double).permitted s.mem = true := by
    rw [atLeaf.destination]
    exact result_writes windows stage.output i align fits
  have read_eq (m : Crypto.RISCV64.Memory) (p : Addr) :
      readLimbs m p = readWords m p := by unfold readWords; rfl
  have leftReduced : (readLimbs s.mem (s.reg 11)).value < modulus := by rw [atLeaf.left, read_eq]; exact canA
  have rightReduced : (readLimbs s.mem (s.reg 12)).value < modulus := by rw [atLeaf.right, read_eq]; exact canB
  rcases stage with ⟨op, output, a, b⟩
  cases op with
  | add =>
    have tableAddr : Crypto.BlsFpAdd.RISCV64.constantAddr s.pc = (poolRegion c.cpu).base := by
      rw [Crypto.BlsFpAdd.RISCV64.constantAddr,atLeaf.pc]
      change c.cpu.pc+(BitVec.ofInt 64 riscvAddDelta)+43768#64 = c.cpu.pc+37480#64
      rw [BitVec.add_assoc, show BitVec.ofInt 64 riscvAddDelta+43768#64 = 37480#64 by decide +kernel]
    have check : Crypto.BlsFpAdd.RISCV64.CallGrants s :=
      ⟨left,right,fun i ai fits => by rw [tableAddr]; exact windows.table i ai (by change _ ≤ 56; omega),store⟩
    have modulus : readLimbs s.mem (Crypto.BlsFpAdd.RISCV64.constantAddr s.pc) = modulusWords := by
      rw [tableAddr]; exact pool.words
    obtain ⟨path, mem, ret, stack⟩ := execute_add placed atLeaf.pc modulus leftReduced rightReduced check
    let x := readLimbs s.mem (s.reg 11)
    let y := readLimbs s.mem (s.reg 12)
    let words := Crypto.BlsFpAdd.addResidues x y
    let out := runDecoded Crypto.BlsFpAdd.RISCV64.code s
    have repr : words.value = Crypto.BlsFpAdd.reference x.bytes y.bytes :=
      Crypto.BlsFpAdd.residues_reference x y leftReduced rightReduced
    have numeric : words.value = Operation.residue .add (operandValue (layout c.cpu) s.mem a)
        (operandValue (layout c.cpu) s.mem b) := by
      rw [repr,Crypto.BlsFpAdd.reference,ofLE_words,ofLE_words]
      dsimp only [x,y]
      rw [atLeaf.left,atLeaf.right,read_eq,read_eq]
      rfl
    have effect : StageEffect (layout c.cpu) ⟨.add,output,a,b⟩ s.mem out.mem :=
      leaf_result (s := s) (out := out) (backing := s.mem) (answer := words)
        valid atLeaf.destination mem (fun _ _ => rfl) numeric
    have regs := Crypto.BlsFp2Mul.RISCV64.addition_registers s
    exact ⟨path,effect,regs.out,regs.left,regs.right,stack,ret⟩
  | sub =>
    have tableAddr : Crypto.BlsFpSub.RISCV64.constantAddr s.pc = (poolRegion c.cpu).base := by
      rw [Crypto.BlsFpSub.RISCV64.constantAddr,atLeaf.pc]
      change c.cpu.pc+(BitVec.ofInt 64 riscvSubDelta)+43288#64 = c.cpu.pc+37480#64
      rw [BitVec.add_assoc, show BitVec.ofInt 64 riscvSubDelta+43288#64 = 37480#64 by decide +kernel]
    have check : Crypto.BlsFpSub.RISCV64.CallGrants s :=
      ⟨left,right,fun i ai fits => by rw [tableAddr]; exact windows.table i ai (by change _ ≤ 56; omega),store⟩
    have modulus : readLimbs s.mem (Crypto.BlsFpSub.RISCV64.constantAddr s.pc) = modulusWords := by
      rw [tableAddr]; exact pool.words
    obtain ⟨path, mem, ret, stack⟩ := execute_subtract placed atLeaf.pc modulus check
    let x := readLimbs s.mem (s.reg 11)
    let y := readLimbs s.mem (s.reg 12)
    let words := Crypto.BlsFpSub.subtractResidues x y
    let out := runDecoded Crypto.BlsFpSub.RISCV64.code s
    have repr : words.value = Crypto.BlsFpSub.reference x.bytes y.bytes :=
      Crypto.BlsFpSub.residues_reference x y leftReduced rightReduced
    have numeric : words.value = Operation.residue .sub (operandValue (layout c.cpu) s.mem a)
        (operandValue (layout c.cpu) s.mem b) := by
      rw [repr,Crypto.BlsFpSub.reference,ofLE_words,ofLE_words]
      dsimp only [x,y]
      rw [atLeaf.left,atLeaf.right,read_eq,read_eq]
      rfl
    have effect : StageEffect (layout c.cpu) ⟨.sub,output,a,b⟩ s.mem out.mem :=
      leaf_result (s := s) (out := out) (backing := s.mem) (answer := words)
        valid atLeaf.destination mem (fun _ _ => rfl) numeric
    have regs := Crypto.BlsFp2Mul.RISCV64.subtraction_registers s
    exact ⟨path,effect,regs.out,regs.left,regs.right,stack,ret⟩
  | mul =>
    have tableAddr : Crypto.BlsFpMul.RISCV64.poolAddress s = (poolRegion c.cpu).base := by
      rw [Crypto.BlsFpMul.RISCV64.poolAddress,atLeaf.pc]
      change c.cpu.pc+(BitVec.ofInt 64 riscvMulDelta)+46232#64 = c.cpu.pc+37480#64
      rw [BitVec.add_assoc, show BitVec.ofInt 64 riscvMulDelta+46232#64 = 37480#64 by decide +kernel]
    have spill : Crypto.Kzg.FrMul.RISCV64.stackRegion s = (layout c.cpu).spill := by
      unfold Crypto.Kzg.FrMul.RISCV64.stackRegion Crypto.Kzg.FrMul.RISCV64.savedStack
      rw [atLeaf.stack]
      change (⟨c.cpu.reg 2-736#64-80#64,80⟩ : Region) = ⟨c.cpu.reg 2-816#64,80⟩
      have addr : c.cpu.reg 2-736#64-80#64 = c.cpu.reg 2-816#64 := by bv_omega
      rw [addr]
    have areaA : Crypto.BlsFpMul.RISCV64.leftRegion s = a.region (layout c.cpu) := by
      have w := (operand_extent valid a).2.1
      change (⟨s.reg 11,48⟩ : Region) = a.region (layout c.cpu)
      rw [atLeaf.left, ← w]
    have areaB : Crypto.BlsFpMul.RISCV64.rightRegion s = b.region (layout c.cpu) := by
      have w := (operand_extent valid b).2.1
      change (⟨s.reg 12,48⟩ : Region) = b.region (layout c.cpu)
      rw [atLeaf.right, ← w]
    have out : Crypto.BlsFpMul.RISCV64.resultRegion s = workSlot (layout c.cpu) output := by
      unfold Crypto.BlsFpMul.RISCV64.resultRegion
      rw [atLeaf.destination]
      rfl
    have poolRegionEq : Crypto.BlsFpMul.RISCV64.constantRegion s = poolRegion c.cpu := by
      unfold Crypto.BlsFpMul.RISCV64.constantRegion
      rw [tableAddr]
      rfl
    have spillValid : (layout c.cpu).spill.Valid := by
      rw [spill_slice]
      exact BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 672≤1408; decide) (by decide)
    have poolSafe : (layout c.cpu).spill.Disjoint (poolRegion c.cpu) :=
      fun p both => c.stackPool p ⟨spill_inside c p both.1,both.2⟩
    have foot : Crypto.BlsFpMul.RISCV64.Footprints s := by

      constructor
      · rwa [spill]
      · rw [out]; exact workSlot_valid valid _
      · rw [areaA]; exact (operand_extent valid a).1
      · rw [areaB]; exact (operand_extent valid b).1
      · rw [poolRegionEq]; exact c.poolValid
      · rw [spill,out]
        exact (operand_extent valid (.temporary output)).2.2
      · rw [spill,areaA]; exact (operand_extent valid a).2.2
      · rw [spill,areaB]; exact (operand_extent valid b).2.2
      · rw [spill,poolRegionEq]; exact poolSafe
      · rw [areaA,out]; exact operand_alias valid output a
      · rw [areaB,out]; exact operand_alias valid output b
    have stackAddr : Crypto.Kzg.FrMul.RISCV64.savedStack s = (layout c.cpu).spill.base :=
      congrArg Region.base spill
    have check : Crypto.BlsFpMul.RISCV64.CallGrants s := by
      refine ⟨left,right,?_,store,?_,?_⟩
      · intro i ai fits; rw [tableAddr]; exact windows.table i ai fits
      · intro i ai fits; rw [stackAddr]; exact windows.spillRead i ai (by change _ ≤ 80; omega)
      · intro i ai fits; rw [stackAddr]; exact windows.spillWrite i ai (by change _ ≤ 80; omega)
    have tableWords := Crypto.BlsFpMul.RISCV64.load_limbs_outside s foot.stack _ foot.constants foot.constantsSeparate
      (by change 48≤56; decide)
    have inverse := Crypto.Kzg.FrMul.RISCV64.read_outside_stack s foot.stack _ foot.constants foot.constantsSeparate 48
      (by change 56≤56; decide)
    have rhs := Crypto.BlsFpMul.RISCV64.load_limbs_outside s foot.stack _ foot.right foot.rightSeparate (by change 48≤48; decide)
    have inputs : Crypto.BlsFpMul.RISCV64.Inputs s := by
      rw [poolRegionEq] at tableWords inverse
      refine ⟨?_,?_,?_⟩
      · rw [tableAddr]; exact tableWords.trans pool.words
      · rw [tableAddr]; exact inverse.trans pool.inverse
      · exact (congrArg Words.value rhs).symm ▸ rightReduced
    obtain ⟨answer, path, result⟩ := execute_montgomery placed atLeaf.pc inputs check
    obtain ⟨numeric⟩ := Crypto.BlsFp2Mul.RISCV64.multiplication_value foot result
    have regs := Crypto.BlsFp2Mul.RISCV64.multiplication_registers foot result
    have value := numeric.value
    rw [atLeaf.left,atLeaf.right,read_eq,read_eq] at value
    have frame (p : Addr) (away : ¬(layout c.cpu).spill.Contains p) :
        (Crypto.Kzg.FrMul.RISCV64.savedMemory s).cells p = s.mem.cells p := by
      exact Crypto.Kzg.FrMul.RISCV64.save_outside s foot.stack p (by rwa [spill])
    have effect : StageEffect (layout c.cpu) ⟨.mul,output,a,b⟩ s.mem
        (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.code s).mem :=
      leaf_result (stage := ⟨.mul,output,a,b⟩) (s := s)
        (out := Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.code s)
        (backing := Crypto.Kzg.FrMul.RISCV64.savedMemory s) (answer := numeric.result)
        valid atLeaf.destination numeric.memory frame value
    have runEq : runDecoded (leafCode .mul) s =
        Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.code s :=
      Crypto.AES128CTR.RISCV64.run_core Crypto.BlsFpMul.RISCV64.code s
    change Path c.cpu s (observations (leafCode .mul) s) _ ∧ _
    rw [runEq]
    exact ⟨path,effect,regs.out,regs.left,regs.right,numeric.stack,numeric.pc⟩

end Crypto.BlsG1AddAffine.RISCV64
