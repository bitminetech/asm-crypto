import Proofs.BlsFpPow.RISCVPublicSquares
import Proofs.BlsFpPow.RISCVPublicDigit

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU)

private def multiplied (base : Addr) (s : CPU) : CPU := childOutput base 5 (execute multiplyArgs s)

private theorem multiply_setup_pc {base : Addr} {s : CPU} (i : Fin 16)
    (digit : s.reg 21#5 = BitVec.ofNat 64 i.val) (pc : s.pc = base + BitVec.ofNat 64 340) :
    (execute multiplyArgs s).pc = callAddress base 5 := by
  rw [(multiply_pointers s i digit).pc, pc, BitVec.add_assoc]
  rfl

private theorem digit_slot_addr {base : Addr} {c : Invocation base} {s : CPU} (f : CallerFrame c s) (i : Fin 16) :
    tableAddress s i.val = (slot c.cpu (digitSlot i)).base := by
  rw [tableAddress, f.work.stack, slot_address]
  rfl

set_option maxRecDepth 16000 in
theorem multiply_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU} (power : Nat) (i : Fin 16)
    (left : Accumulator a s power) (right : Accumulator b t power)
    (digitS : s.reg 21#5 = BitVec.ofNat 64 i.val) (digitT : t.reg 21#5 = BitVec.ofNat 64 i.val)
    (pcS : s.pc = base + BitVec.ofNat 64 340) (pcT : t.pc = base + BitVec.ofNat 64 340)
    (imgS : Images base s) (imgT : Images base t) :
    ∃ events, events.length = Crypto.BlsFpMul.RISCV64.code.length + 7 ∧
      Native base s events (multiplied base s) ∧ Native base t events (multiplied base t) ∧
      Accumulator a (multiplied base s) (power + i.val) ∧ Accumulator b (multiplied base t) (power + i.val) ∧
      (multiplied base s).pc = base + 364#64 ∧ (multiplied base t).pc = base + 364#64 ∧
      (multiplied base s).reg 19#5 = s.reg 19#5 ∧ (multiplied base t).reg 19#5 = t.reg 19#5 := by
  have beforeS := multiply_args_path a pcS imgS
  have beforeT := multiply_args_path b pcT imgT
  have equal := (fetch_linear_public multiplyArgs (pcS.trans pcT.symm) multiply_linear).1
  have same : Serial base t (observations multiplyArgs s) (execute multiplyArgs t) := equal.symm ▸ beforeT
  obtain ⟨events, size, pathS, pathT, accS, accT, retS, retT, idxS, idxT⟩ :=
    accumulator_public pub left right 5 (digitSlot i) (multiply_pointers s i digitS) (multiply_pointers t i digitT)
      (digit_slot_addr left.frame i) (digit_slot_addr right.frame i) (left.entries i) (right.entries i)
      beforeS same (multiply_setup_pc i digitS pcS) (multiply_setup_pc i digitT pcT) imgS imgT
  have finish : returnAddress base 5 = base + 364#64 := by
    rw [returnAddress, callAddress, BitVec.add_assoc]
    rfl
  refine ⟨events, ?_, pathS, pathT, accS, accT, retS.trans finish, retT.trans finish, idxS, idxT⟩
  rw [size, observations_count]
  change 6 + (Crypto.BlsFpMul.RISCV64.code.length + 1) = _
  omega

private theorem branch_result_pc {s : CPU} {base : Addr} {n : Nat} (start : s.pc = base + 312#64)
    (select : (DigitSite.round.out s).pc =
      s.pc + 24#64 + (if DigitSite.round.taken n then DigitSite.round.displacement else 4#64)) :
    (DigitSite.round.out s).pc = base + (if n = 0 then 364#64 else 340#64) := by
  rw [select, start]
  by_cases zero : n = 0 <;> simp [DigitSite.taken, DigitSite.displacement, zero, BitVec.add_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem choose_product_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (i : Fin 96) (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.pc = base + 312#64) (pcT : t.pc = base + 312#64)
    (indexS : s.reg 19 = BitVec.ofNat 64 i.val) (indexT : t.reg 19 = BitVec.ofNat 64 i.val)
    (imgS : Images base s) (imgT : Images base t) :
    ∃ outS outT events, events.length ≤ Crypto.BlsFpMul.RISCV64.code.length + 15 ∧
      Native base s events outS ∧ Native base t events outT ∧
      Accumulator a outS (power + digit a.exponentWords.value i.val) ∧
      Accumulator b outT (power + digit a.exponentWords.value i.val) ∧
      outS.pc = base + 364#64 ∧ outT.pc = base + 364#64 ∧
      outS.reg 19 = BitVec.ofNat 64 i.val ∧ outT.reg 19 = BitVec.ofNat 64 i.val := by
  let site := DigitSite.round
  let d := digit a.exponentWords.value i.val
  let inspectedS := site.out s
  let inspectedT := site.out t
  have sameValue : digit b.exponentWords.value i.val = d := by rw [← pub.value]
  obtain ⟨takeS, digitS, idxS, expS, dstS, spS, memS⟩ :=
    site.effect s a.exponentWords.value i indexS (exponent_word_at a left.frame i)
  obtain ⟨takeT, digitT, idxT, expT, dstT, spT, memT⟩ :=
    site.effect t b.exponentWords.value i indexT (exponent_word_at b right.frame i)
  have nextS := left.move (left.frame.pure spS dstS expS memS) memS
  have nextT := right.move (right.frame.pure spT dstT expT memT) memT
  have ptr : s.reg 18 = t.reg 18 := left.frame.exponent.trans (pub.exponent.trans right.frame.exponent.symm)
  have trace := digit_inspection_public site i indexS indexT (pcS.trans pcT.symm) ptr
  have prepS := digit_path a site left.frame i indexS pcS imgS.wrapper imgS.wrapPlacement
  have prepT := digit_path b site right.frame i indexT pcT imgT.wrapper imgT.wrapPlacement
  have shared : Serial base t (observations site.inspection s) inspectedT := trace.symm ▸ prepT
  have atS : inspectedS.pc = base + (if d = 0 then 364#64 else 340#64) := branch_result_pc pcS takeS
  have atT := branch_result_pc pcT takeT
  rw [sameValue] at atT digitT
  by_cases zero : d = 0
  · refine ⟨_, _, _, ?_, Native.ofWrapper prepS, Native.ofWrapper shared, ?_, ?_, ?_, ?_,
      idxS.trans indexS, idxT.trans indexT⟩
    · change 8 ≤ Crypto.BlsFpMul.RISCV64.code.length + 15
      omega
    · change Accumulator a inspectedS (power + d)
      simpa only [zero, Nat.add_zero] using nextS
    · change Accumulator b inspectedT (power + d)
      simpa only [zero, Nat.add_zero] using nextT
    · simpa only [zero, if_true] using atS
    · simpa only [zero, if_true] using atT
  · let n : Fin 16 := ⟨d, digit_bound ..⟩
    obtain ⟨events, size, multiplyS, multiplyT, resS, resT, retS, retT, keptS, keptT⟩ :=
      multiply_public pub power n nextS nextT digitS digitT
        (by simpa only [if_neg zero] using atS) (by simpa only [if_neg zero] using atT)
        (imgS.wrapper_run prepS) (imgT.wrapper_run prepT)
    refine ⟨_, _, _, ?_, (Native.ofWrapper prepS).append multiplyS, (Native.ofWrapper shared).append multiplyT,
      resS, resT, retS, retT, keptS.trans (idxS.trans indexS), keptT.trans (idxT.trans indexT)⟩
    rw [List.length_append, size]
    change 8 + (Crypto.BlsFpMul.RISCV64.code.length + 7) ≤ _
    omega

end Crypto.BlsFpPow.RISCV64
