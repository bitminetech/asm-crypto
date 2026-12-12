import Proofs.KzgFrPow.X86ControlPublic

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

private theorem skip_public {s t : Cpu} (pc : s.rip = t.rip) :
    powEvents [skipRounds] s = powEvents [skipRounds] t := by
  change [(s.rip, skipRounds, [])] = [(t.rip, skipRounds, [])]
  rw [pc]

set_option maxRecDepth 8192 in
theorem scan_public {base : Val} {e : ExponentWords}
    {a₀ b₀ : Authority} (n : Nat) (bound : n < 256) {s t : Cpu}
    (a : ScanResources base a₀ s e) (b : ScanResources base b₀ t e)
    (pcS : s.rip = base + 0x83#64) (pcT : t.rip = base + 0x83#64)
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
      have firstPC : (enteredTest s).rip = base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using first.pc
      have secondPC : (enteredTest t).rip = base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using second.pc
      have latch : powEvents TestKind.scan.latch (enteredTest s) = powEvents TestKind.scan.latch (enteredTest t) := by
        exact TestKind.scan.latch_public first.resources.live second.resources.live (firstPC.trans secondPC.symm)
      have left := scan_latch first.resources firstPC i first.count
      have right := scan_latch second.resources secondPC i second.count
      have skipper : powEvents [skipRounds] (resumedScan s) = powEvents [skipRounds] (resumedScan t) :=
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
      have firstPC : (enteredTest s).rip = base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using first.pc
      have secondPC : (enteredTest t).rip = base + 0x99#64 := by
        simpa only [i, bit, Bool.false_eq_true, if_false] using second.pc
      have latch : powEvents TestKind.scan.latch (enteredTest s) = powEvents TestKind.scan.latch (enteredTest t) := by
        exact TestKind.scan.latch_public first.resources.live second.resources.live (firstPC.trans secondPC.symm)
      have left := scan_latch first.resources firstPC i first.count
      have right := scan_latch second.resources secondPC i second.count
      have pcA : (resumedScan s).rip = base + 0x83#64 := by
        simpa only [i, Nat.succ_ne_zero, if_false] using left.pc
      have pcB : (resumedScan t).rip = base + 0x83#64 := by
        simpa only [i, Nat.succ_ne_zero, if_false] using right.pc
      have nextS : (resumedScan s).regs.get .r12 = BitVec.ofNat 64 n := left.count (by dsimp [i]; omega)
      have nextT : (resumedScan t).regs.get .r12 = BitVec.ofNat 64 n := right.count (by dsimp [i]; omega)
      have same := left.frame.exp.trans (first.frame.exp.trans (ptr.trans (right.frame.exp.trans second.frame.exp).symm))
      have tail : scanEvents e (n + 1) (resumedScan s) = scanEvents e (n + 1) (resumedScan t) :=
        recurse (by omega) left.resources right.resources pcA pcB nextS nextT same
      simp only [bit, Bool.false_eq_true, if_false, Nat.succ_ne_zero, latch, tail]
    · simp only [bit, if_true]

end Crypto.Kzg.FrPow.X86_64
