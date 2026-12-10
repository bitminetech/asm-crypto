import Proofs.BlsG1Add.X86StandardAddSubResources
import Proofs.BlsG1Add.X86StandardStage

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFp2Mul (FieldWrite fieldValue)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)

theorem add_stage {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.add,i,a,b⟩ s) (placed : Placed base s)
    (pc : s.rip = Image.add.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base .add).base = Crypto.BlsFpNeg.modulusWords)
    (left : operandValue (layout c.cpu) (byteView s.mem) a < modulus)
    (right : operandValue (layout c.cpu) (byteView s.mem) b < modulus)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpAdd.X86_64.Standard.fullCode s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧
      StageEffect (layout c.cpu) ⟨.add,i,a,b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 := by
  have lv : (memoryWords s (s.regs.get .rdi)).value < modulus := by rw [words_view,atLeaf.left]; exact left
  have rv : (memoryWords s (s.regs.get .rsi)).value < modulus := by rw [words_view,atLeaf.right]; exact right
  obtain ⟨trace,run,mem,active,back,stack,zero⟩ := execute_add pc (placed.images .add) live
    (add_boundary c atLeaf pc live pool lv rv ret)
    ⟨(c.codeRights .add).code,(c.codeRights .add).separate⟩ (add_grants c atLeaf)
  let x := memoryWords s (s.regs.get .rdi)
  let y := memoryWords s (s.regs.get .rsi)
  let answer := Crypto.BlsFpAdd.addResidues x y
  have repr : answer.value = Crypto.BlsFpAdd.reference x.bytes y.bytes :=
    Crypto.BlsFpAdd.residues_reference x y lv rv
  have numeric : answer.value = Operation.residue .add (operandValue (layout c.cpu) (byteView s.mem) a)
      (operandValue (layout c.cpu) (byteView s.mem) b) := by
    rw [repr, Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words]
    dsimp only [x,y]
    rw [words_view,words_view,atLeaf.left,atLeaf.right]
    rfl
  have stores : FieldWrite (writeWords (byteView s.mem) (s.regs.get .rdx)
      (Crypto.BlsFpSub.addLimbs x y).1) (byteView (execute Crypto.BlsFpAdd.X86_64.Standard.fullCode s).mem)
      (workSlot (layout c.cpu) i).base answer := by
    rw [mem,atLeaf.destination]
    exact FieldWrite.of_store _ _ _ (workSlot_valid (layout_valid c) i)
  have effect : StageEffect (layout c.cpu) ⟨.add,i,a,b⟩ (byteView s.mem)
      (byteView (execute Crypto.BlsFpAdd.X86_64.Standard.fullCode s).mem) := by
    refine ⟨?_, ?_⟩
    · unfold temporaryValue fieldValue
      rw [stores.result]; exact numeric
    · intro p noSpill noResult
      apply (stores.outside p noResult).trans
      apply writeWords_outside
      rw [atLeaf.destination]
      exact caller_outside_delta _ (workSlot_valid (layout_valid c) i) p noResult
  exact ⟨trace,run,effect,active,back,stack,zero⟩


theorem sub_stage {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.sub,i,a,b⟩ s) (placed : Placed base s)
    (pc : s.rip = Image.sub.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base .sub).base = Crypto.BlsFpNeg.modulusWords)
    (left : operandValue (layout c.cpu) (byteView s.mem) a < modulus)
    (right : operandValue (layout c.cpu) (byteView s.mem) b < modulus)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpSub.X86_64.Standard.fullCode s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧
      StageEffect (layout c.cpu) ⟨.sub,i,a,b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 := by
  have lv : (memoryWords s (s.regs.get .rdi)).value < modulus := by rw [words_view,atLeaf.left]; exact left
  have rv : (memoryWords s (s.regs.get .rsi)).value < modulus := by rw [words_view,atLeaf.right]; exact right
  obtain ⟨trace,run,mem,active,back,stack,zero⟩ := execute_subtract pc (placed.images .sub) live
    (sub_boundary c atLeaf pc live pool ret)
    ⟨(c.codeRights .sub).code,(c.codeRights .sub).separate⟩ (sub_grants c atLeaf)
  let x := memoryWords s (s.regs.get .rdi)
  let y := memoryWords s (s.regs.get .rsi)
  let answer := Crypto.BlsFpSub.subtractResidues x y
  have repr : answer.value = Crypto.BlsFpSub.reference x.bytes y.bytes :=
    Crypto.BlsFpSub.residues_reference x y lv rv
  have numeric : answer.value = Operation.residue .sub (operandValue (layout c.cpu) (byteView s.mem) a)
      (operandValue (layout c.cpu) (byteView s.mem) b) := by
    rw [repr, Crypto.BlsFpSub.reference, ofLE_words, ofLE_words]
    dsimp only [x,y]
    rw [words_view,words_view,atLeaf.left,atLeaf.right]
    rfl
  have effect := child_effect (layout_valid c) atLeaf.destination mem (fun _ _ => rfl) numeric
  exact ⟨trace,run,effect,active,back,stack,zero⟩

end Crypto.BlsG1Add.Standard.X86_64
