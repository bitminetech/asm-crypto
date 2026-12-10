import Proofs.BlsFpPow.ARMStandardRound
import Proofs.BlsFpPow.ARMStandardSquarePublic
import Proofs.BlsFpPow.ARMStandardComputeDigitPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem round_body_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp} {left n : Nat}
    (first : RoundEntry c s a left n) (second : RoundEntry d t b left n) (positive : 0 < left) (fits : left ≤ 96)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value) :
    ∃ outS outT events, events.length ≤ 2317 ∧ LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧
      WorkingMemory c outS ∧ WorkingMemory d outT ∧ outS.status = .Running ∧ outT.status = .Running ∧
      outS.pc = base + 428#64 ∧ outT.pc = base + 428#64 ∧
      (readWords outS.mem (slot c.cpu 0).base).value = powerValue a (n * 16 + digit c.exponentWords.value (left - 1)) ∧
      (readWords outT.mem (slot d.cpu 0).base).value = powerValue b (n * 16 + digit d.exponentWords.value (left - 1)) ∧
      (∀ j : Fin 16, 0 < j.val → (readWords outS.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val) ∧
      (∀ j : Fin 16, 0 < j.val → (readWords outT.mem (slot d.cpu (tableSlot j)).base).value = powerValue b j.val) ∧
      outS.readReg64 .x19 = s.readReg64 .x19 ∧ outT.readReg64 .x19 = t.readReg64 .x19 ∧
      outS.readReg64 .x20 = s.readReg64 .x20 ∧ outT.readReg64 .x20 = t.readReg64 .x20 ∧
      outS.readReg64 .x21 = s.readReg64 .x21 ∧ outT.readReg64 .x21 = t.readReg64 .x21 := by
  let i : Fin 96 := ⟨left - 1, by omega⟩
  have pcS : s.pc = base + 280#64 := by simpa only [Nat.ne_of_gt positive, if_false] using first.pc
  have pcT : t.pc = base + 280#64 := by simpa only [Nat.ne_of_gt positive, if_false] using second.pc
  obtain ⟨u, v, early, earlyCount, one, two, workS, workT, liveS, liveT, valS, valT,
    keptS, keptT, atS, atT, s19, t19, s20, t20, s21, t21⟩ :=
    four_squares_paired a b n first.work second.work first.live second.live first.acc second.acc pcS pcT codeS codeT mulS mulT stack
  have tableS : ∀ j : Fin 16, 0 < j.val → (readWords u.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val := by
    intro j pos
    rw [keptS (tableSlot j) (by change 2 ≤ j.val + 1; omega)]
    exact first.table j pos
  have tableT : ∀ j : Fin 16, 0 < j.val → (readWords v.mem (slot d.cpu (tableSlot j)).base).value = powerValue b j.val := by
    intro j pos
    rw [keptT (tableSlot j) (by change 2 ≤ j.val + 1; omega)]
    exact second.table j pos
  have idxS : u.readReg64 .x21 = BitVec.ofNat 64 i.val := s21.trans (first.index (Nat.ne_of_gt positive))
  have idxT : v.readReg64 .x21 = BitVec.ofNat 64 i.val := t21.trans (second.index (Nat.ne_of_gt positive))
  have addrS := s20.trans first.address
  have addrT := t20.trans second.address
  have wcS := one.keeps_code codeS
  have wcT := two.keeps_code codeT
  have mcS := one.keeps_code mulS
  have mcT := two.keeps_code mulT
  obtain ⟨late, lateCount, three, four⟩ := compute_digit_paired i workS workT liveS liveT atS atT idxS idxT addrS addrT wcS wcT mcS mcT a b (n * 16) valS valT tableS tableT stack address exponent
  obtain ⟨_, _, resultS, otherS, endS, _, activeS, finalS, _, _, r19s, r20s, r21s⟩ :=
    compute_digit_exact c i workS liveS atS idxS addrS wcS mcS a (n * 16) valS tableS
  obtain ⟨_, _, resultT, otherT, endT, _, activeT, finalT, _, _, r19t, r20t, r21t⟩ :=
    compute_digit_exact d i workT liveT atT idxT addrT wcT mcT b (n * 16) valT tableT
  refine ⟨_, _, early ++ late, ?_, one.append three, two.append four, finalS, finalT, activeS, activeT,
    endS, endT, resultS, resultT, ?_, ?_, r19s.trans s19, r19t.trans t19,
    r20s.trans s20, r20t.trans t20, r21s.trans s21, r21t.trans t21⟩
  · rw [List.length_append, earlyCount]; omega
  · intro j pos
    rw [otherS (tableSlot j) (by change 2 ≤ j.val + 1; omega)]
    exact tableS j pos
  · intro j pos
    rw [otherT (tableSlot j) (by change 2 ≤ j.val + 1; omega)]
    exact tableT j pos

end Crypto.BlsFpPow.ARM64.Standard
