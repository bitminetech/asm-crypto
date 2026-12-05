import Proofs.KzgFrPow.RISCVScan
import Proofs.KzgFrInverse.RISCVPublicControl

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.X25519.Invert.RISCV64 (observations)

private theorem skip_public {s t : CPU} (pc : s.pc = t.pc) :
    observations [skipRounds] s = observations [skipRounds] t := by
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

set_option maxRecDepth 8192 in
theorem scan_public {base : Addr} {e : ExponentWords}
    (n : Nat) (bound : n < 256) {s t : CPU}
    (a : RoundResources base s e) (b : RoundResources base t e)
    (pcS : s.pc = powerBase base + 0x60#64) (pcT : t.pc = powerBase base + 0x60#64)
    (countS : s.reg 19#5 = BitVec.ofNat 64 n) (countT : t.reg 19#5 = BitVec.ofNat 64 n)
    (ptr : s.reg 18#5 = t.reg 18#5) :
    scanEvents e (n + 1) s = scanEvents e (n + 1) t := by
  induction n generalizing s t with
  | zero =>
    let i : Fin 256 := ⟨0, by decide⟩
    have test := TestSite.scan.observations_public (pcS.trans pcT.symm) ptr i countS countT
    conv_lhs => rw [scanEvents]
    conv_rhs => rw [scanEvents]
    rw [test]
    cases bit : e.value.testBit 0
    · have first := scan_test a pcS i countS
      have second := scan_test b pcT i countT
      have firstPC : (tested s).pc = powerBase base + 0x78#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using first.pc
      have secondPC : (tested t).pc = powerBase base + 0x78#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using second.pc
      have latch : observations TestSite.scan.latch (tested s) = observations TestSite.scan.latch (tested t) := by
        rw [TestSite.latch_observations, TestSite.latch_observations, firstPC, secondPC]
      have left := scan_latch first.resources firstPC i first.count
      have right := scan_latch second.resources secondPC i second.count
      have skipper : observations [skipRounds] (resumed s) = observations [skipRounds] (resumed t) :=
        skip_public (left.pc.trans right.pc.symm)
      simp only [bit, Bool.false_eq_true, if_false, if_true, latch, skipper]
    · simp only [bit, if_true]
  | succ n recurse =>
    let i : Fin 256 := ⟨n + 1, bound⟩
    have test := TestSite.scan.observations_public (pcS.trans pcT.symm) ptr i countS countT
    conv_lhs => rw [scanEvents]
    conv_rhs => rw [scanEvents]
    rw [test]
    cases bit : e.value.testBit (n + 1)
    · have first := scan_test a pcS i countS
      have second := scan_test b pcT i countT
      have firstPC : (tested s).pc = powerBase base + 0x78#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using first.pc
      have secondPC : (tested t).pc = powerBase base + 0x78#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using second.pc
      have latch : observations TestSite.scan.latch (tested s) = observations TestSite.scan.latch (tested t) := by
        rw [TestSite.latch_observations, TestSite.latch_observations, firstPC, secondPC]
      have left := scan_latch first.resources firstPC i first.count
      have right := scan_latch second.resources secondPC i second.count
      have pcA : (resumed s).pc = powerBase base + 0x60#64 := by
        simpa only [i, Nat.succ_ne_zero, if_false] using left.pc
      have pcB : (resumed t).pc = powerBase base + 0x60#64 := by
        simpa only [i, Nat.succ_ne_zero, if_false] using right.pc
      have nextS : (resumed s).reg 19#5 = BitVec.ofNat 64 n := left.count (by dsimp [i]; omega)
      have nextT : (resumed t).reg 19#5 = BitVec.ofNat 64 n := right.count (by dsimp [i]; omega)
      have same := left.frame.exp.trans (first.frame.exp.trans (ptr.trans (right.frame.exp.trans second.frame.exp).symm))
      have tail : scanEvents e (n + 1) (resumed s) = scanEvents e (n + 1) (resumed t) :=
        recurse (by omega) left.resources right.resources pcA pcB nextS nextT same
      simp only [bit, Bool.false_eq_true, if_false, Nat.succ_ne_zero, latch, tail]
    · simp only [bit, if_true]

end Crypto.Kzg.FrPow.RISCV64
