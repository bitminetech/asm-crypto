import Proofs.KzgFrPow.X86Scan

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse.X86_64
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem skip_public {s t : Cpu} (pc : s.rip = t.rip) :
    publicEvents [skipRounds] s = publicEvents [skipRounds] t := by
  change (s.rip, _, _) :: [] = (t.rip, _, _) :: []
  rw [pc]
  rfl

set_option maxRecDepth 8192 in
theorem scan_public {base : Val} {authS authT : Authority} {e : ExponentWords}
    (n : Nat) (bound : n < 256) {s t : Cpu}
    (a : RoundResources base authS s e) (b : RoundResources base authT t e)
    (pcS : s.rip = powerBase base + 0x83#64) (pcT : t.rip = powerBase base + 0x83#64)
    (countS : s.regs.get .r12 = BitVec.ofNat 64 n) (countT : t.regs.get .r12 = BitVec.ofNat 64 n)
    (ptr : s.regs.get .rbp = t.regs.get .rbp) :
    scanEvents e (n + 1) s = scanEvents e (n + 1) t := by
  induction n generalizing s t with
  | zero =>
    let i : Fin 256 := ⟨0, by decide⟩
    have test := TestKind.scan.public i a.live b.live (pcS.trans pcT.symm) ptr countS countT
    conv_lhs => rw [scanEvents]
    conv_rhs => rw [scanEvents]
    rw [test]
    cases bit : e.value.testBit 0
    · have first := scan_test a pcS i countS
      have second := scan_test b pcT i countT
      have firstPC : (enteredTest s).rip = powerBase base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using first.pc
      have secondPC : (enteredTest t).rip = powerBase base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using second.pc
      have latch := TestKind.scan.latch_public first.resources.live second.resources.live (firstPC.trans secondPC.symm)
      have left := scan_latch first.resources firstPC i first.count
      have right := scan_latch second.resources secondPC i second.count
      have skipper : publicEvents [skipRounds] (resumedScan s) = publicEvents [skipRounds] (resumedScan t) :=
        skip_public (left.pc.trans right.pc.symm)
      simp only [bit, Bool.false_eq_true, if_false, if_true, latch, skipper]
    · simp only [bit, if_true]
  | succ n recurse =>
    let i : Fin 256 := ⟨n + 1, bound⟩
    have test := TestKind.scan.public i a.live b.live (pcS.trans pcT.symm) ptr countS countT
    conv_lhs => rw [scanEvents]
    conv_rhs => rw [scanEvents]
    rw [test]
    cases bit : e.value.testBit (n + 1)
    · have first := scan_test a pcS i countS
      have second := scan_test b pcT i countT
      have firstPC : (enteredTest s).rip = powerBase base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using first.pc
      have secondPC : (enteredTest t).rip = powerBase base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using second.pc
      have latch := TestKind.scan.latch_public first.resources.live second.resources.live (firstPC.trans secondPC.symm)
      have left := scan_latch first.resources firstPC i first.count
      have right := scan_latch second.resources secondPC i second.count
      have pcA : (resumedScan s).rip = powerBase base + 0x83#64 := by
        simpa only [i, Nat.succ_ne_zero, if_false] using left.pc
      have pcB : (resumedScan t).rip = powerBase base + 0x83#64 := by
        simpa only [i, Nat.succ_ne_zero, if_false] using right.pc
      have nextS : (resumedScan s).regs.get .r12 = BitVec.ofNat 64 n := left.count (by dsimp [i]; omega)
      have nextT : (resumedScan t).regs.get .r12 = BitVec.ofNat 64 n := right.count (by dsimp [i]; omega)
      have same := left.frame.exp.trans (first.frame.exp.trans (ptr.trans (right.frame.exp.trans second.frame.exp).symm))
      have tail : scanEvents e (n + 1) (resumedScan s) = scanEvents e (n + 1) (resumedScan t) :=
        recurse (by omega) left.resources right.resources pcA pcB nextS nextT same
      simp only [bit, Bool.false_eq_true, if_false, Nat.succ_ne_zero, latch, tail]
    · simp only [bit, if_true]

end Crypto.Kzg.FrPow.X86_64
