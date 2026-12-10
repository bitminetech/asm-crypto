import Proofs.BlsG1Add.X86StandardLeafSave
import Proofs.BlsG1Add.X86StandardPool
import Proofs.BlsG1Add.X86StandardStage

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpMul.X86_64 (DataPermitted)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave wordsAt savedBase constantWord pack_words)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem exact_mul_pool (base : Val) :
    (poolRegion base .mul).base = Image.mul.address base + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.x86ModulusOffset := by
  simp only [poolRegion, Image.address, BitVec.add_assoc]
  rfl

private theorem window {a : Authority} {p : Val} {size : Nat} (write : Bool)
    (granted : ∀ j < size, canonical (p + BitVec.ofNat 64 j) = true ∧
      (if write then a.writable else a.readable) (p + BitVec.ofNat 64 j))
    (off width : Nat) (fits : off + width ≤ size) :
    DataPermitted a ⟨write, p + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, hj, rfl⟩
  change j < width at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  cases write <;> exact granted (off + j) (by omega)

private theorem mul_grants {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.mul,i,a,b⟩ s) :
    Crypto.BlsFpMul.X86_64.StandardCall.CallGrants c.authority (Image.mul.address base) s := by
  have read (o : Operand) (j : Nat) (h : j < 48) :
      canonical ((o.region (layout c.cpu)).base + BitVec.ofNat 64 j) = true ∧
        c.authority.readable ((o.region (layout c.cpu)).base + BitVec.ofNat 64 j) :=
    (region_operand c o).2 _ (caller_region_contains_offset _ (region_operand c o).1 j
      (by cases o <;> exact h))
  have output (j : Nat) (h : j < 48) :
      canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
        c.authority.writable (s.regs.get .rdx + BitVec.ofNat 64 j) := by
    rw [atLeaf.destination]
    exact result_write c i _ (caller_region_contains_offset _ (workSlot_valid (layout_valid c) i) _ h)
  have saved (j : Nat) (fit : j < 56) :
      (stackRegion c.cpu).Contains (savedBase s + BitVec.ofNat 64 j) := by
    rw [saved_base c atLeaf]
    exact spill_inside c _ (caller_region_contains_offset _ (spill_valid c) j (by change j < 64; omega))
  have link (j : Nat) (fits : j < 8) : canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      c.authority.readable (s.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [atLeaf.stack, ← call_base]
    exact call_slot_read c _ (caller_region_contains_offset _ (call_slot_valid c) j fits)
  refine ⟨window false (fun j fits => by rw [atLeaf.left]; exact read a j fits),
    window false (fun j fits => by rw [atLeaf.right]; exact read b j fits), window true output, ?_, ?_, ?_, ?_⟩
  · intro off fits
    exact window (size := 56) false (fun j fit => c.readStack _ (saved j fit)) off 8 fits
  · intro off fits
    exact window (size := 56) true (fun j fit => c.writeStack _ (saved j fit)) off 8 fits
  · simpa only [BitVec.add_zero] using window false link 0 8 (by decide)
  · intro off width lower upper
    have split : off = Crypto.BlsFpMul.Standard.x86ModulusOffset + (off-Crypto.BlsFpMul.Standard.x86ModulusOffset) := by omega
    have addr : Image.mul.address base + BitVec.ofNat 64 off =
        (poolRegion base .mul).base + BitVec.ofNat 64 (off-Crypto.BlsFpMul.Standard.x86ModulusOffset) := by
      conv => lhs; rw [split, BitVec.ofNat_add, ← BitVec.add_assoc, ← exact_mul_pool]
    rw [addr]
    exact window (size := 56) false (fun j h => c.readPool .mul _ (caller_region_contains_offset _ (c.poolValid .mul) j h))
      (off-Crypto.BlsFpMul.Standard.x86ModulusOffset) width (by omega)


attribute [local irreducible] execute afterSave

theorem run_mul {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.mul,i,a,b⟩ s) (placed : Placed base s)
    (pc : s.rip = Image.mul.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base .mul).base = modulusWords)
    (inverted : s.mem.readSize .q ((poolRegion base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧
      ∃ answer, Crypto.BlsFpMul.X86_64.StandardCall.NativeResult s out answer ∧
      wordsAt (afterSave s).mem (s.regs.get .rdi) = wordsAt s.mem (s.regs.get .rdi) ∧
      wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) ∧
      Crypto.BlsFpMul.X86_64.StandardCall.Inputs s (Image.mul.address base) ∧
      trace = Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s := by
  have pa : wordsAt (afterSave s).mem (s.regs.get .rdi) = wordsAt s.mem (s.regs.get .rdi) := by
    rw [atLeaf.left]
    exact pushed_words c atLeaf _ (region_operand c a).1 (spill_operand c a) (by cases a <;> exact Nat.le_refl 48)
  have pb : wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) := by
    rw [atLeaf.right]
    exact pushed_words c atLeaf _ (region_operand c b).1 (spill_operand c b) (by cases b <;> exact Nat.le_refl 48)
  have keep (i : Nat) (fits : i+8 ≤ 56) := pushed_word c atLeaf (poolRegion base .mul) (c.poolValid .mul) (spill_pool c .mul) i fits
  have zero := keep 0 (by decide)
  change (afterSave s).mem.readSize .q ((poolRegion base .mul).base+0#64) =
    s.mem.readSize .q ((poolRegion base .mul).base+0#64) at zero
  simp only [BitVec.add_zero] at zero
  have table : Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (Image.mul.address base) = (poolRegion base .mul).base :=
    (exact_mul_pool base).symm
  have input : Crypto.BlsFpMul.X86_64.StandardCall.Inputs s (Image.mul.address base) := by
    refine ⟨live,pc,?_,?_,?_⟩
    · rw [Crypto.BlsFpMul.X86_64.StandardCall.modulusWords,table,zero,keep 8 (by decide),keep 16 (by decide),
        keep 24 (by decide),keep 32 (by decide),keep 40 (by decide)]
      exact pool
    · unfold constantWord
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← exact_mul_pool, keep 48 (by decide)]
      exact inverted
    · rw [pb,pack_words]
      exact right
  have result : Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s = workSlot (layout c.cpu) i := by
    unfold Crypto.BlsFpMul.X86_64.StandardCall.resultRegion
    rw [atLeaf.destination]
    rfl
  have stack := saved_region c atLeaf
  have apart : (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion s).Disjoint (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion s) := by
    rw [stack,result]
    exact spill_operand c (.temporary i)
  obtain ⟨trace, answer, walk, effect, seen⟩ := execute_montgomery (placed.images .mul)
    ⟨(c.codeRights .mul).code,(c.codeRights .mul).separate⟩ input (mul_grants c atLeaf)
    (by rw [stack]; exact spill_valid c) (by rw [result]; exact workSlot_valid (layout_valid c) i) apart ret
  exact ⟨trace,walk,answer,effect,pa,pb,input,seen⟩


theorem mul_stage {base : Val} (c : Invocation base) {i : Fin 15} {a b : Operand} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) ⟨.mul,i,a,b⟩ s) (placed : Placed base s)
    (pc : s.rip = Image.mul.address base) (live : s.ms = none)
    (pool : memoryWords s (poolRegion base .mul).base = modulusWords)
    (inverted : s.mem.readSize .q ((poolRegion base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : operandValue (layout c.cpu) (byteView s.mem) b < modulus)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s
    ∃ trace, LinkedReplay (family base) c.authority s trace out ∧
      StageEffect (layout c.cpu) ⟨.mul,i,a,b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 ∧
      out.regs.get .rbp = s.regs.get .rbp ∧ out.regs.get .rbx = s.regs.get .rbx := by
  have rightBound : (memoryWords s (s.regs.get .rsi)).value < modulus := by
    rw [words_view,atLeaf.right]; exact right
  obtain ⟨trace,run,answer,result,leftSaved,rightSaved,inputs,observed⟩ :=
    run_mul c atLeaf placed pc live pool inverted rightBound ret
  have value := result.value
  rw [leftSaved,rightSaved,pack_words,pack_words] at value
  have numeric : answer.value = Operation.residue .mul (operandValue (layout c.cpu) (byteView s.mem) a)
      (operandValue (layout c.cpu) (byteView s.mem) b) := by
    have bridge (p : Val) : (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs s.mem p).value =
        (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) p).value := by
      rw [← words_view]
      rfl
    rw [bridge,bridge,atLeaf.left,atLeaf.right] at value
    exact value
  have effect := child_effect (layout_valid c) atLeaf.destination result.memory (pushed_frame c atLeaf) numeric
  exact ⟨trace,run,effect,result.live,result.returns,result.stack,result.status,result.rbp,result.rbx⟩

end Crypto.BlsG1Add.Standard.X86_64
