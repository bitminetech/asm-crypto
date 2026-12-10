import Proofs.BlsG1Add.RISCVStandardFillLoop

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations DataGrants DataOperand FixedOperands data_grants_append run_core)
open Crypto.BlsG1Add.ARM64 (storeWords infinityWord reads_after_stores writes_after_stores)
open Crypto.BlsG1Double (pointValue)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem fill_word_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (a : (Access.write (s.reg 30#5) .double).permitted s.mem = true)
    (b : (Access.write (s.reg 30#5+48#64) .double).permitted s.mem = true)
    (c : (Access.write (s.reg 30#5+96#64) .double).permitted s.mem = true) :
    DataGrants (aesOps fillWord) s := by
  apply DataGrants.of_fixed_operands _ _ [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
  intro op present operand decoded
  have found : operand ∈ (aesOps fillWord).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand :=
    List.mem_filterMap.mpr ⟨op,present,decoded⟩
  change operand ∈ [⟨false,29#5,0#64,.double⟩,⟨true,30#5,0#64,.double⟩,
    ⟨true,30#5,48#64,.double⟩,⟨true,30#5,96#64,.double⟩] at found
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at found
  rcases found with rfl | rfl | rfl | rfl
  · simpa only [DataOperand.access,BitVec.add_zero] using read
  · simpa only [DataOperand.access,BitVec.add_zero] using a
  · exact b
  · exact c

private theorem fill_grants {s t : CPU} {k : Nat} (rights : FillRights s) (old : FillFacts s t k) (fits : k < 6) :
    DataGrants (aesOps fillCode) t := by
  have read := rights.poolRead ⟨k,fits⟩
  have rd : (Access.read (t.reg 29#5) .double).permitted t.mem = true := by
    rw [old.pool,old.memory]
    let p := s.reg 29#5+BitVec.ofNat 64 (8 * k)
    change ((p.toNat % 8 == 0) && s.mem.canRead p 8) = true at read
    change ((p.toNat % 8 == 0) &&
      (storeWords (s.reg 30#5) s.mem (fillWrites (poolWord s) k)).canRead p 8) = true
    rw [Bool.and_eq_true] at read ⊢
    exact ⟨read.1,reads_after_stores _ _ _ _ _ read.2⟩
  have wr (j : Nat) (near : j < 18) :
      (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * j)) .double).permitted t.mem = true := by
    rw [old.memory]
    let p := s.reg 30#5+BitVec.ofNat 64 (8 * j)
    have known := rights.store ⟨j,near⟩
    change ((p.toNat % 8 == 0) && (storeWords _ _ _).canWrite p 8) = true
    rw [writes_after_stores]
    exact known
  have a : (Access.write (t.reg 30#5) .double).permitted t.mem = true := old.dst.symm ▸ wr k (by omega)
  have b : (Access.write (t.reg 30#5+48#64) .double).permitted t.mem = true := by
    rw [old.dst,BitVec.add_assoc,show 48#64 = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add,
      show 8 * k+48 = 8 * (k+6) by omega]
    exact wr _ (by omega)
  have c : (Access.write (t.reg 30#5+96#64) .double).permitted t.mem = true := by
    rw [old.dst,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add,
      show 8 * k+96 = 8 * (k+12) by omega]
    exact wr _ (by omega)
  rw [fillCode,aesOps,List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨fill_word_grants _ rd a b c,DataGrants.no_memory _ _ rfl⟩

def fillTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | k+1 => fillTrace s k ++ observations (aesOps fillCode) (fillLoop s k)

theorem fill_path {initial s : CPU} (placed : Placed initial s)
    (pc : s.pc = Image.selector.addr initial+178#64) (rights : FillRights s)
    (count : s.reg 7#5 = 6#64) (n : Nat) (bound : n ≤ 6) :
    Path initial s (fillTrace s n) (fillLoop s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    have head := ih (by omega)
    have old := fill_facts s rights count k (by omega)
    have pos : (fillLoop s k).pc = Image.selector.addr initial+178#64 := by
      rw [old.pc,if_neg (by omega : k ≠ 6),pc]
    have path := Path.one (head.keeps_placed placed) Image.selector exact_fill pos (fill_grants rights old (by omega))
    have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps fillCode) (fillLoop s k) =
        execute fillCode (fillLoop s k) := run_core _ _
    rw [ran] at path
    exact head.append path

theorem infinity_value (s : CPU) (rights : FillRights s) (count : s.reg 7#5 = 6#64) :
    pointValue (fillLoop s 6).mem (s.reg 30#5) =
      ((readWords s.mem (s.reg 29#5)).value,(readWords s.mem (s.reg 29#5)).value,0) := by
  let out := (fillLoop s 6).mem
  have word (i : Fin 3) (j : Fin 6) :
      out.read64 (s.reg 30#5+BitVec.ofNat 64 (48 * Fin.val i)+BitVec.ofNat 64 (8 * Fin.val j)) =
        if i.val < 2 then poolWord s j.val else 0#64 := by
    let index : Fin 18 := ⟨6 * Fin.val i+j.val,by have := i.isLt; have := j.isLt; omega⟩
    have hit := fill_loaded_word s rights count index
    change out.read64 (s.reg 30#5+BitVec.ofNat 64 (8 * (6 * Fin.val i+j.val))) = _ at hit
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 48 * Fin.val i+8 * Fin.val j = 8 * (6 * Fin.val i+j.val) by omega,hit]
    unfold infinityWord
    change (if 6 * Fin.val i+j.val < 12 then poolWord s ((6 * Fin.val i+j.val)%6) else 0#64) = _
    have mod : (6 * Fin.val i+j.val)%6 = j.val := by omega
    have early : 6 * Fin.val i+j.val < 12 ↔ i.val < 2 := by have := j.isLt; omega
    simp only [mod,early]
  have lane0 : readWords out (s.reg 30#5) = readWords s.mem (s.reg 29#5) := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [poolWord] using word 0 0),
      (by simpa [poolWord] using word 0 1),
      (by simpa [poolWord] using word 0 2),
      (by simpa [poolWord] using word 0 3),
      (by simpa [poolWord] using word 0 4),
      (by simpa [poolWord] using word 0 5)⟩
  have lane1 : readWords out (s.reg 30#5+48#64) = readWords s.mem (s.reg 29#5) := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [poolWord] using word 1 0),
      (by simpa [poolWord] using word 1 1),
      (by simpa [poolWord] using word 1 2),
      (by simpa [poolWord] using word 1 3),
      (by simpa [poolWord] using word 1 4),
      (by simpa [poolWord] using word 1 5)⟩
  have lane2 : readWords out (s.reg 30#5+96#64) = ⟨0#64,0#64,0#64,0#64,0#64,0#64⟩ := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [poolWord] using word 2 0),
      (by simpa [poolWord] using word 2 1),
      (by simpa [poolWord] using word 2 2),
      (by simpa [poolWord] using word 2 3),
      (by simpa [poolWord] using word 2 4),
      (by simpa [poolWord] using word 2 5)⟩
  unfold pointValue BlsFp2Mul.fieldValue
  change ((readWords out (s.reg 30#5)).value,(readWords out (s.reg 30#5+48#64)).value,
    (readWords out (s.reg 30#5+96#64)).value) = _
  rw [lane0,lane1,lane2]
  rfl

end Crypto.BlsG1Add.Standard.RISCV64
