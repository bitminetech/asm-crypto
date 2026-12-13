import Proofs.ChaCha20.KernelBV
import Models.X86SHA256SHADecode
import Reference.WordModel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.WordModel (Word smallSigma0 smallSigma1)

def abef (s : Spec.State) : BitVec 128 := X86.shaPack s.a s.b s.e s.f
def cdgh (s : Spec.State) : BitVec 128 := X86.shaPack s.c s.d s.g s.h

theorem lanes (a b c d : Word) :
    X86.shaD (X86.shaPack a b c d) 0 = d ∧
    X86.shaD (X86.shaPack a b c d) 1 = c ∧
    X86.shaD (X86.shaPack a b c d) 2 = b ∧
    X86.shaD (X86.shaPack a b c d) 3 = a := by
  unfold X86.shaD X86.shaPack
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_kernel

/-- Two SHA-NI rounds return ABEF. The former ABEF is precisely CDGH of
the new state, so alternating destinations yields a complete state. -/
theorem sha256rnds2 (s : Spec.State) (k0 k1 w0 w1 : Word) :
    let s' := Spec.step (Spec.step s k0 w0) k1 w1
    X86.sha256rnds2W (cdgh s) (abef s) (k0 + w0) (k1 + w1) = abef s' ∧
    abef s = cdgh s' := by
  rcases lanes s.a s.b s.e s.f with ⟨ab0, ab1, ab2, ab3⟩
  rcases lanes s.c s.d s.g s.h with ⟨cd0, cd1, cd2, cd3⟩
  constructor
  · simp only [X86.sha256rnds2W, abef, cdgh, ab0, ab1, ab2, ab3, cd0, cd1, cd2, cd3,
      X86.shaRound, Spec.step, X86.shaSum0, X86.shaSum1, Spec.large0, Spec.large1,
      X86.shaCh, X86.shaMaj, BitVec.add_assoc]
  · rfl

theorem sha256msg1 (a b c d e : Word) :
    X86.sha256msg1W (X86.shaPack d c b a) e =
      X86.shaPack (d + smallSigma0 e) (c + smallSigma0 d)
        (b + smallSigma0 c) (a + smallSigma0 b) := by
  rcases lanes d c b a with ⟨l0, l1, l2, l3⟩
  simp only [X86.sha256msg1W, l0,l1,l2,l3]
  rfl

theorem sha256msg2 (a b c d e f : Word) :
    X86.sha256msg2W (X86.shaPack d c b a) e f =
      let n0 := a + smallSigma1 e
      let n1 := b + smallSigma1 f
      X86.shaPack (d + smallSigma1 n1) (c + smallSigma1 n0) n1 n0 := by
  rcases lanes d c b a with ⟨l0, l1, l2, l3⟩
  simp only [X86.sha256msg2W, l0,l1,l2,l3]
  rfl

theorem paddd_pack (a b c d e f g h : Word) :
    X86.vbinApply .addd (X86.shaPack d c b a) (X86.shaPack h g f e) =
      X86.shaPack (d + h) (c + g) (b + f) (a + e) := by
  let x := X86.shaPack d c b a
  let y := X86.shaPack h g f e
  let wordSum (i : Nat) := (X86.shaD x i + X86.shaD y i).setWidth 128
  change 0#128 ||| (wordSum 0 <<< 0) ||| (wordSum 1 <<< 32) ||| (wordSum 2 <<< 64) |||
    (wordSum 3 <<< 96) = _
  rcases lanes d c b a with ⟨x0, x1, x2, x3⟩
  rcases lanes h g f e with ⟨y0, y1, y2, y3⟩
  simp only [wordSum, x, y, x0, x1, x2, x3, y0, y1, y2, y3]
  generalize a + e = lo, b + f = midLo, c + g = midHi, d + h = hi
  unfold X86.shaPack
  bv_kernel

theorem palignr_four (a b c d e f g h : Word) :
    X86.valignrApply (X86.shaPack h g f e) (X86.shaPack d c b a) 4 =
      X86.shaPack e d c b := by
  unfold X86.valignrApply
  change ((((X86.shaPack h g f e).setWidth 256 <<< 128) |||
    (X86.shaPack d c b a).setWidth 256) >>> 32).setWidth 128 = _
  unfold X86.shaPack
  bv_kernel

theorem unpckhq_same (a b c d : Word) :
    X86.vbinApply .unpckhq (X86.shaPack d c b a) (X86.shaPack d c b a) =
      X86.shaPack d c d c := by
  let hi := (X86.shaPack d c b a).extractLsb' 64 64
  change 0#128 ||| (hi.setWidth 128 <<< 0) ||| (hi.setWidth 128 <<< 64) = _
  dsimp only [hi, X86.shaPack]
  bv_kernel

def scheduleGroup (block : Vector Word 16) (i : Nat) : BitVec 128 :=
  let w := Spec.messageWord block
  X86.shaPack (w (i + 3)) (w (i + 2)) (w (i + 1)) (w i)

/-- MSG1, PALIGNR/PADDD and MSG2 advance a group by one full schedule window. -/
theorem schedule_group_advance (block : Vector Word 16) (i : Nat) :
    let w := Spec.messageWord block
    X86.sha256msg2W
      (X86.vbinApply .addd (X86.sha256msg1W (scheduleGroup block i) (w (i + 4)))
        (X86.valignrApply (scheduleGroup block (i + 12)) (scheduleGroup block (i + 8)) 4))
      (w (i + 14)) (w (i + 15)) = scheduleGroup block (i + 16) := by
  let w := Spec.messageWord block
  have next (t : Nat) :
      w (t + 16) = w t + smallSigma0 (w (t + 1)) + w (t + 9) + smallSigma1 (w (t + 14)) := by
    change Spec.messageWord block (t + 16) = _
    conv_lhs => rw [Spec.messageWord]
    rw [dif_neg (by omega : ¬ t + 16 < 16)]
    simp only [show t + 16 - 16 = t by omega, show t + 16 - 15 = t + 1 by omega,
      show t + 16 - 7 = t + 9 by omega, show t + 16 - 2 = t + 14 by omega]
    rfl
  simp only [scheduleGroup, sha256msg1, palignr_four, paddd_pack, sha256msg2]
  have n0 := next i
  have n1 := next (i + 1)
  have n2 := next (i + 2)
  have n3 := next (i + 3)
  dsimp only [w] at n0 n1 n2 n3
  simp only [Nat.add_assoc, Nat.reduceAdd] at n0 n1 n2 n3 ⊢
  rw [n3, n2, n1, n0]

private def firstRoundOffsets : Vector Nat 16 := #v[
  0xf7, 0x117, 0x13b, 0x15f, 0x18a, 0x1b5, 0x1e0, 0x20b,
  0x235, 0x260, 0x28b, 0x2b6, 0x2e1, 0x30c, 0x333, 0x35a]

private def secondRoundOffsets : Vector Nat 16 := #v[
  0xff, 0x11f, 0x143, 0x179, 0x1a4, 0x1cf, 0x1fa, 0x225,
  0x24f, 0x27a, 0x2a5, 0x2d0, 0x2fb, 0x326, 0x34d, 0x362]

def firstRounds : X86.Instr := ⟨.vsha .rnds2 .x2 .x1, 4⟩
def secondRounds : X86.Instr := ⟨.vsha .rnds2 .x1 .x2, 4⟩

theorem round_instructions_decode (group : Fin 16) :
    decodeAt image (firstRoundOffsets.get group) = some firstRounds ∧
    decodeAt image (secondRoundOffsets.get group) = some secondRounds := by
  fin_cases group <;> decide +kernel

private theorem rnds2_step (cpu : X86.Cpu) (dst src : X86.XmmReg) (running : cpu.stopped = false) :
    X86.step ⟨.vsha .rnds2 dst src, 4⟩ cpu =
      (cpu.setXmm dst (X86.sha256rnds2W (cpu.getXmm dst) (cpu.getXmm src)
        (X86.shaD (cpu.getXmm .x0) 0) (X86.shaD (cpu.getXmm .x0) 1))).advance 4 := by
  unfold X86.step
  rw [running]
  rfl

theorem first_rounds_execute (cpu : X86.Cpu) (s : Spec.State) (k0 k1 w0 w1 rest2 rest3 : Word)
    (running : cpu.stopped = false) (x1 : cpu.getXmm .x1 = abef s)
    (x2 : cpu.getXmm .x2 = cdgh s)
    (x0 : cpu.getXmm .x0 = X86.shaPack rest3 rest2 (k1 + w1) (k0 + w0)) :
    X86.step firstRounds cpu =
      (cpu.setXmm .x2 (abef (Spec.step (Spec.step s k0 w0) k1 w1))).advance 4 := by
  rw [firstRounds, rnds2_step _ _ _ running, x0, x1, x2]
  rcases lanes rest3 rest2 (k1 + w1) (k0 + w0) with ⟨low, high, _, _⟩
  rw [low, high, (sha256rnds2 s k0 k1 w0 w1).1]

theorem second_rounds_execute (cpu : X86.Cpu) (s : Spec.State) (k0 k1 w0 w1 rest2 rest3 : Word)
    (running : cpu.stopped = false) (x2 : cpu.getXmm .x2 = abef s)
    (x1 : cpu.getXmm .x1 = cdgh s)
    (x0 : cpu.getXmm .x0 = X86.shaPack rest3 rest2 (k1 + w1) (k0 + w0)) :
    X86.step secondRounds cpu =
      (cpu.setXmm .x1 (abef (Spec.step (Spec.step s k0 w0) k1 w1))).advance 4 := by
  rw [secondRounds, rnds2_step _ _ _ running, x0, x1, x2]
  rcases lanes rest3 rest2 (k1 + w1) (k0 + w0) with ⟨low, high, _, _⟩
  rw [low, high, (sha256rnds2 s k0 k1 w0 w1).1]

end Crypto.X86_64.SHA
