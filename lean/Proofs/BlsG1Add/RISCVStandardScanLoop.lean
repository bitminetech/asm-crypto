import Proofs.BlsG1Add.RISCVStandardScan

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations DataGrants DataOperand FixedOperands run_core data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

def scanLoop (compare : Bool) (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => execute (scanCode compare) (scanLoop compare s n)

def reduceWords (compare : Bool) (s : CPU) : Nat → Addr
  | 0 => s.reg 5#5
  | n+1 =>
    let x := s.mem.read64 (s.reg 29#5 + BitVec.ofNat 64 (8 * n))
    let y := if compare then s.mem.read64 (s.reg 30#5 + BitVec.ofNat 64 (8 * n)) else 0#64
    reduceWords compare s n ||| (x ^^^ y)

structure ScanFacts (compare : Bool) (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = s.mem
  left : t.reg 29#5 = s.reg 29#5 + BitVec.ofNat 64 (8 * n)
  right : t.reg 30#5 = s.reg 30#5 + if compare then BitVec.ofNat 64 (8 * n) else 0#64
  count : t.reg 7#5 = BitVec.ofNat 64 (6 - n)
  result : t.reg 5#5 = reduceWords compare s n
  preserved : ∀ r : BitVec 5, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 →
    r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r
  pc : t.pc = if n = 6 then s.pc + (if compare then 26#64 else 16#64) else s.pc

theorem scan_facts (compare : Bool) (s : CPU) (counter : s.reg 7#5 = 6#64) (n : Nat) (bound : n ≤ 6) :
    ScanFacts compare s (scanLoop compare s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl,?_,?_,counter,rfl,fun _ _ _ _ _ _ _ => rfl,rfl⟩
    · simp [scanLoop]
    · cases compare <;> simp [scanLoop]
  | succ n ih =>
    let t := scanLoop compare s n
    let next := execute (scanCode compare) t
    have p : ScanFacts compare s t n := ih (by omega)
    have q : ScanStep compare t next := scan_step compare t
    change ScanFacts compare s next (n+1)
    refine ⟨q.memory.trans p.memory,?_,?_,?_,?_,
      fun r a b c d e f => (q.unchanged r a b c d e f).trans (p.preserved r a b c d e f),?_⟩
    · rw [q.left,p.left,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [q.right,p.right]
      cases compare
      · simp
      · simp only [if_true]
        rw [BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
        congr 2
    · rw [q.count,p.count]
      apply BitVec.eq_of_toNat_eq
      have lo : 6 - n < 2^64 := by omega
      have hi : 6 - (n+1) < 2^64 := by omega
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
      change (2^64-1+(6 - n)) % 2^64 = 6 - (n+1)
      rw [show 2^64-1+(6 - n) = 6 - (n+1)+2^64 by omega, Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    · rw [q.result,p.result,scanWord,p.left,p.right,p.memory,reduceWords]
      cases compare <;> rfl
    · have early : n ≠ 6 := by omega
      have final : BitVec.ofNat 64 (6 - n) = 1#64 ↔ n+1 = 6 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        change 6 - n = 1 ↔ n+1 = 6
        omega
      rw [q.pc,p.pc,if_neg early,p.count]
      simp only [final]

structure ScanRights (compare : Bool) (s : CPU) : Prop where
  left : ∀ i : Fin 6, (Access.read (s.reg 29#5+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true
  right : compare = true →
    ∀ i : Fin 6, (Access.read (s.reg 30#5+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true

private theorem scan_grants (compare : Bool) (s : CPU)
    (left : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (right : compare = true → (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (aesOps (scanCode compare)) s := by
  cases compare
  · have one : DataGrants (aesOps ([Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0#64) 4])) s := by
      have seen : (Access.read (s.reg 29#5+0#64) .double).permitted s.mem && true = true := by
        rw [BitVec.add_zero,left]; rfl
      exact ⟨seen,trivial⟩
    exact (data_grants_append _ _ _).mpr ⟨one,DataGrants.no_memory _ _ rfl⟩
  · let reads : List Crypto.Poly1305.RISCV64.Op :=
      [Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0#64) 4,
       Crypto.Poly1305.RISCV64.scalar (.load .double 28 30 0#64) 4]
    have both : DataGrants (aesOps reads) s := by
      apply DataGrants.of_fixed_operands _ _ [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
      intro op present operand decode
      have address : operand ∈ (aesOps reads).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand :=
        List.mem_filterMap.mpr ⟨op,present,decode⟩
      change operand ∈ [⟨false,29#5,0#64,.double⟩, ⟨false,30#5,0#64,.double⟩] at address
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at address
      rcases address with rfl | rfl
      · simpa only [DataOperand.access,BitVec.add_zero] using left
      · simpa only [DataOperand.access,BitVec.add_zero] using right rfl
    exact (data_grants_append _ _ _).mpr ⟨both,DataGrants.no_memory _ _ rfl⟩

def scanTrace (compare : Bool) (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => scanTrace compare s n ++ observations (aesOps (scanCode compare)) (scanLoop compare s n)

theorem scan_path {initial s : CPU} {off : Nat} (compare : Bool) (placed : Placed initial s)
    (pc : s.pc = Image.selector.addr initial + BitVec.ofNat 64 off)
    (code : checkFragment riscvSelectInstructions off (aesOps (scanCode compare)) = true)
    (counter : s.reg 7#5 = 6#64) (rights : ScanRights compare s) (n : Nat) (bound : n ≤ 6) :
    Path initial s (scanTrace compare s n) (scanLoop compare s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    let t := scanLoop compare s k
    have head := ih (by omega)
    have known : ScanFacts compare s t k := scan_facts compare s counter k (by omega)
    have left : (Access.read (t.reg 29#5) .double).permitted t.mem = true := by
      rw [known.left,known.memory]
      exact rights.left ⟨k,by omega⟩
    have right (h : compare = true) : (Access.read (t.reg 30#5) .double).permitted t.mem = true := by
      rw [known.right,if_pos (show compare = true from h),known.memory]
      exact rights.right h ⟨k,by omega⟩
    have pos : t.pc = Image.selector.addr initial + BitVec.ofNat 64 off := by
      rw [known.pc,if_neg (by omega : k ≠ 6),pc]
    have next := Path.one (head.keeps_placed placed) Image.selector code pos (scan_grants compare t left right)
    have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps (scanCode compare)) (scanLoop compare s k) =
        execute (scanCode compare) (scanLoop compare s k) := run_core _ _
    rw [ran] at next
    exact head.append next

theorem reduced_limbs (compare : Bool) (s : CPU) (empty : s.reg 5#5 = 0#64) :
    reduceWords compare s 6 =
      (if compare then xorWords (readWords s.mem (s.reg 29#5)) (readWords s.mem (s.reg 30#5))
        else readWords s.mem (s.reg 29#5)).orReduce := by
  cases compare <;>
    simp [reduceWords,empty,xorWords,readWords,Words.orReduce,BitVec.or_assoc]

end Crypto.BlsG1Add.Standard.RISCV64
