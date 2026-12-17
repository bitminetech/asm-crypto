import Proofs.BlsG2Uncompress.RISCVEntry
import Proofs.BlsG2Uncompress.Zero
import Proofs.BlsG1Uncompress.RISCVInfinityZero

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zeroCycle zero_cycle_effect)

def zeroIndex : ZeroSite → Nat
  | .infinityX => 62
  | .infinityYZ => 79
  | .finiteZ => 136

def zeroBase : ZeroSite → Crypto.RISCV64.Reg
  | .infinityX | .infinityYZ => 18
  | .finiteZ => 2

def zeroSetup (site : ZeroSite) : List Op :=
  [insn (.addi 30 (zeroBase site) (BitVec.ofNat 64 site.offset)) 4,
   insn (.addi 7 0 (BitVec.ofNat 64 site.words)) 2]

theorem zero_code (site : ZeroSite) :
    (code.drop (zeroIndex site)).take 6 = zeroSetup site ++ zeroCycle := by
  cases site <;> decide +kernel

structure ZeroReady (site : ZeroSite) (s t : CPU) : Prop where
  dest : t.reg 30#5 = site.dest (s.reg 18#5) (s.reg 2#5)
  count : t.reg 7#5 = BitVec.ofNat 64 site.words
  memory : t.mem = s.mem

theorem zero_setup_effect (site : ZeroSite) (s : CPU) : ZeroReady site s (execute (zeroSetup site) s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [zeroSetup, zeroBase, ZeroSite.dest, execute, insn, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance]

private theorem last_zero (site : ZeroSite) (n : Nat) (fit : n < site.words) :
    (BitVec.ofNat 64 site.words - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = site.words := by
  have bound := words_range site
  constructor
  · intro h
    have same := BitVec.sub_add_cancel (BitVec.ofNat 64 site.words) (BitVec.ofNat 64 n)
    rw [h, BitVec.add_comm, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at same
    have val := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2^64),
      Nat.mod_eq_of_lt (by omega : site.words < 2^64)] at val
    exact val
  · intro h
    rw [← h, BitVec.ofNat_add]
    bv_omega

set_option maxRecDepth 15000 in
theorem zero_prefix (site : ZeroSite) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 site.words) (n : Nat) (fits : n ≤ site.words) :
    let out := zeroLoop s n
    out.mem = writeWords s.mem (s.reg 30#5) (fun _ => 0#64) n ∧
      out.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n) ∧
      out.reg 7#5 = BitVec.ofNat 64 site.words - BitVec.ofNat 64 n ∧
      out.pc = (if n = site.words then s.pc + 12#64 else s.pc) := by
  induction n with
  | zero => exact ⟨rfl, by simp [zeroLoop], by simpa using count, by cases site <;> rfl⟩
  | succ n ih =>
    let mid := zeroLoop s n
    obtain ⟨mem, dest, ctr, pc⟩ := ih (by omega)
    obtain ⟨writes, inc, decr, branch⟩ := zero_cycle_effect mid
    change (execute zeroCycle mid).mem = _ ∧ (execute zeroCycle mid).reg 30#5 = _ ∧
      (execute zeroCycle mid).reg 7#5 = _ ∧ (execute zeroCycle mid).pc = _
    refine ⟨by rw [writes, mem, dest]; rfl, ?_, ?_, ?_⟩
    · rw [inc, dest, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [decr, ctr, BitVec.sub_sub, BitVec.ofNat_add]
    · rw [branch, pc, if_neg (by omega : n ≠ site.words), ctr]
      by_cases last : n + 1 = site.words
      · rw [if_pos last, if_pos ((last_zero site n (by omega)).mpr last)]
      · rw [if_neg last, if_neg (mt (last_zero site n (by omega)).mp last)]

theorem zero_output (site : ZeroSite) (s : CPU) :
    (zeroLoop (execute (zeroSetup site) s) site.words).mem =
      writeWords s.mem (site.dest (s.reg 18#5) (s.reg 2#5)) (fun _ => 0#64) site.words := by
  have setup := zero_setup_effect site s
  have out := zero_prefix site (execute (zeroSetup site) s) setup.count site.words (Nat.le_refl _)
  rw [out.1, setup.memory, setup.dest]

#print axioms zero_code
#print axioms zero_setup_effect
#print axioms zero_prefix
#print axioms zero_output

end Crypto.BlsG2Uncompress.RISCV64
