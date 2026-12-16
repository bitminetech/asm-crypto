import Proofs.KzgFft.RISCVOperations
import Proofs.KzgFft.Index
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def IndexResult (s t : CPU) (lo hi root : BitVec 64) :=
   t.mem = s.mem ∧ t.pc = s.pc + 38#64 ∧
  t.reg 24#5 = lo ∧ t.reg 25#5 = hi ∧ t.reg 29#5 = root ∧
  t.reg 2#5 = s.reg 2#5 ∧
  t.reg 8#5 = s.reg 8#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = s.reg 21#5 ∧
  t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧
  t.reg 26#5 = s.reg 26#5 ∧
  t.reg 27#5 = s.reg 27#5

theorem indices_effect (s : CPU) :
    let d := ((s.reg 21#5).setWidth 6).toNat
    let e := ((s.reg 21#5 + 1#64).setWidth 6).toNat
    let h := 1#64 <<< d
    let offset := s.reg 23#5 &&& (h - 1#64)
    let l := ((s.reg 23#5 >>> d) <<< e) + offset
    IndexResult s (runCode indices s) l (l+h) (s.reg 22#5 * offset) := by
  have mul (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat * y.toNat) = x * y := by rw [BitVec.ofNat_mul]; simp
  simp (config := {decide := true}) only [mul,IndexResult,indices_bytes,indicesOps,
    runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    List.foldl_cons,List.foldl_nil,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.pc_put,Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance,Crypto.RISCV64.memory_advance,BitVec.add_assoc,
    if_neg,if_pos,BitVec.add_zero,BitVec.zero_add,BitVec.sub_eq_add_neg,
    and_true,true_and]
  all_goals repeat' constructor

theorem indices_correct (s : CPU) (d j m : Nat) (hd : d < 59) (hj : j < 2^64)
    (depth : s.reg 21#5 = BitVec.ofNat 64 d) (index : s.reg 23#5 = BitVec.ofNat 64 j)
    (factor : s.reg 22#5 = BitVec.ofNat 64 m) :
    IndexResult s (runCode indices s) (BitVec.ofNat 64 (low (2^d) j))
      (BitVec.ofNat 64 (high (2^d) j)) (BitVec.ofNat 64 (twiddle m (2^d) j)) := by
  have a := indices_effect s
  dsimp only at a
  have inc : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d+1) := (BitVec.ofNat_add _ _).symm
  rw [depth,index,factor,inc,
    shift_count (show d < 64 by omega),shift_count (show d+1 < 64 by omega),
    low_word hj (by omega),high_word,twiddle_word m hj (by omega)] at a
  exact a

#print axioms indices_correct
end Crypto.Kzg.Fft.RISCV64
