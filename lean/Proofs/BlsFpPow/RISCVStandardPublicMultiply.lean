import Proofs.BlsFpPow.RISCVStandardPublicSquares
import Proofs.BlsFpPow.RISCVStandardPublicCopy
import Proofs.BlsFpPow.RISCVStandardMultiply
import Proofs.BlsFpPow.RISCVStandardPublicDigit

namespace Crypto.BlsFpPow.RISCV64.Standard
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64 (execute runCopy)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

private theorem ready_args {base : Addr} (c : Invocation base) {s : CPU} {power : Nat} (i : Fin 16)
    (positive : 0 < i.val) (current : ActiveAccumulator c s 0 power)
    (digit : s.reg 21#5 = BitVec.ofNat 64 i.val) :
    ProductOperands c 5 (execute multiplyArgs s) 1 0 (digitSlot i) := by
  have setup := multiply_pointers s i digit
  have frame := current.frame.pure setup.stack setup.output setup.exponent setup.memory
  have zero : s.reg 2#5 = (slot c.cpu 0).base := by rw [current.frame.work.stack, slot_address]; simp
  have one : s.reg 2#5 + 48#64 = (slot c.cpu 1).base := by rw [current.frame.work.stack, slot_address]; rfl
  have other : tableAddress s i.val = (slot c.cpu (digitSlot i)).base := by rw [tableAddress, current.frame.work.stack, slot_address]; rfl
  have different : (1 : Slot) ≠ digitSlot i := by intro h; have e := congrArg Fin.val h; simp [digitSlot] at e; omega
  exact ⟨frame.work, setup.dest.trans one, setup.left.trans zero, setup.right.trans other, by decide, different⟩

private theorem ready_pc {base : Addr} {s : CPU} (i : Fin 16)
    (digit : s.reg 21#5 = BitVec.ofNat 64 i.val) (pc : s.pc = base + 340#64) :
    (execute multiplyArgs s).pc = callAddress base 5 := by
  rw [(multiply_pointers s i digit).pc, pc, BitVec.add_assoc]; rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem multiply_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU} (power : Nat) (i : Fin 16)
    (positive : 0 < i.val) (left : ActiveAccumulator a s 0 power) (right : ActiveAccumulator b t 0 power)
    (digitS : s.reg 21#5 = BitVec.ofNat 64 i.val) (digitT : t.reg 21#5 = BitVec.ofNat 64 i.val)
    (pcS : s.pc = base + 340#64) (pcT : t.pc = base + 340#64) (imgS : Images base s) (imgT : Images base t) :
    ∃ outS outT events, events.length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 46 ∧
      Native base s events outS ∧ Native base t events outT ∧
      ActiveAccumulator a outS 0 (power + i.val) ∧ ActiveAccumulator b outT 0 (power + i.val) ∧
      outS.pc = base + 390#64 ∧ outT.pc = base + 390#64 ∧ outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 := by
  let preS := execute multiplyArgs s
  let preT := execute multiplyArgs t
  let midS := childOutput base 5 preS
  let midT := childOutput base 5 preT
  have ms := multiply_pointers s i digitS
  have mt := multiply_pointers t i digitT
  have argsS := ready_args a i positive left digitS
  have argsT := ready_args b i positive right digitT
  have srcS : s.reg 2#5 = (slot a.cpu 0).base := by rw [left.frame.work.stack, slot_address]; simp
  have srcT : t.reg 2#5 = (slot b.cpu 0).base := by rw [right.frame.work.stack, slot_address]; simp
  have dstS : s.reg 2#5 + 48#64 = (slot a.cpu 1).base := by rw [left.frame.work.stack, slot_address]; rfl
  have dstT : t.reg 2#5 + 48#64 = (slot b.cpu 1).base := by rw [right.frame.work.stack, slot_address]; rfl
  have rhsS : tableAddress s i.val = (slot a.cpu (digitSlot i)).base := by rw [tableAddress, left.frame.work.stack, slot_address]; rfl
  have rhsT : tableAddress t i.val = (slot b.cpu (digitSlot i)).base := by rw [tableAddress, right.frame.work.stack, slot_address]; rfl
  have neq : (1 : Slot) ≠ digitSlot i := by intro h; have e := congrArg Fin.val h; simp [digitSlot] at e; omega
  have frontS := multiply_args_path a pcS imgS
  have frontT := multiply_args_path b pcT imgT
  obtain ⟨prodS, valS, retS, idxS⟩ := active_call a left 5 ms dstS srcS rhsS (by decide) (by decide) neq
    (left.entries i positive) frontS (ready_pc i digitS pcS) imgS
  obtain ⟨prodT, valT, retT, idxT⟩ := active_call b right 5 mt dstT srcT rhsT (by decide) (by decide) neq
    (right.entries i positive) frontT (ready_pc i digitT pcT) imgT
  have traceFront := (fetch_linear_public multiplyArgs (pcS.trans pcT.symm) multiply_linear).1
  have traceChild := call_public pub 5 argsS argsT (ready_pc i digitS pcS) (ready_pc i digitT pcT)
  have finish : returnAddress base 5 = base + 364#64 := by
    rw [returnAddress, callAddress, BitVec.add_assoc]; rfl
  have midPCs : midS.pc = base + 364#64 ∧ midT.pc = base + 364#64 :=
    ⟨retS.trans finish, retT.trans finish⟩
  obtain ⟨copyS, accS, endS, ixS⟩ := copy_back_exact a valS midPCs.1 (prodS.keep_images imgS)
  obtain ⟨copyT, accT, endT, ixT⟩ := copy_back_exact b valT midPCs.2 (prodT.keep_images imgT)
  let pS := copy_back_pointers midS
  let pT := copy_back_pointers midT
  have cpcS : (execute copyBackArgs midS).pc = base + 372#64 := by rw [pS.pc, midPCs.1, BitVec.add_assoc]; rfl
  have cpcT : (execute copyBackArgs midT).pc = base + 372#64 := by rw [pT.pc, midPCs.2, BitVec.add_assoc]; rfl
  have stackSame : midS.reg 2#5 = midT.reg 2#5 := valS.frame.work.stack.trans (pub.local_stack.trans valT.frame.work.stack.symm)
  have copyTrace : observations copyBackArgs midS ++ repeatedCopyEvents (execute copyBackArgs midS).pc (source (execute copyBackArgs midS)) (target (execute copyBackArgs midS)) 6 =
      observations copyBackArgs midT ++ repeatedCopyEvents (execute copyBackArgs midT).pc (source (execute copyBackArgs midT)) (target (execute copyBackArgs midT)) 6 := by
    rw [(fetch_linear_public copyBackArgs (midPCs.1.trans midPCs.2.symm) copy_back_linear).1,
      cpcS, cpcT, pS.src, pT.src, pS.dst, pT.dst, stackSame]
  have trace : observations multiplyArgs s ++ productEvents base 5 preS = observations multiplyArgs t ++ productEvents base 5 preT := by rw [traceFront, traceChild]
  have commonProd : Native base t (observations multiplyArgs s ++ productEvents base 5 preS) midT := trace.symm ▸ prodT
  have commonCopy := copyTrace.symm ▸ copyT
  refine ⟨_, _, _, ?_, prodS.append (Native.ofWrapper copyS), commonProd.append (Native.ofWrapper commonCopy), accS, accT, endS, endT, ixS.trans idxS, ixT.trans idxT⟩
  rw [List.length_append, List.length_append, product_count, observations_count, List.length_append, observations_count]
  change 6 + (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 1) + (3 + 36) = _
  omega


private theorem branch_result_pc {s : CPU} {base : Addr} {n : Nat} (start : s.pc = base + 312#64)
    (select : (DigitSite.round.out s).pc =
      s.pc + 24#64 + (if DigitSite.round.taken n then DigitSite.round.displacement else 4#64)) :
    (DigitSite.round.out s).pc = base + (if n = 0 then 390#64 else 340#64) := by
  rw [select, start]
  by_cases zero : n = 0 <;> simp [DigitSite.taken, DigitSite.displacement, zero, BitVec.add_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem choose_product_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (i : Fin 96) (power : Nat) (left : ActiveAccumulator a s 0 power) (right : ActiveAccumulator b t 0 power)
    (pcS : s.pc = base + 312#64) (pcT : t.pc = base + 312#64)
    (indexS : s.reg 19 = BitVec.ofNat 64 i.val) (indexT : t.reg 19 = BitVec.ofNat 64 i.val)
    (imgS : Images base s) (imgT : Images base t) :
    ∃ outS outT events, events.length ≤ Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 54 ∧
      Native base s events outS ∧ Native base t events outT ∧
      ActiveAccumulator a outS 0 (power + digit a.exponentWords.value i.val) ∧
      ActiveAccumulator b outT 0 (power + digit a.exponentWords.value i.val) ∧
      outS.pc = base + 390#64 ∧ outT.pc = base + 390#64 ∧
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
  have atS : inspectedS.pc = base + (if d = 0 then 390#64 else 340#64) := branch_result_pc pcS takeS
  have atT := branch_result_pc pcT takeT
  rw [sameValue] at atT digitT
  by_cases zero : d = 0
  · refine ⟨_, _, _, ?_, Native.ofWrapper prepS, Native.ofWrapper shared, ?_, ?_, ?_, ?_,
      idxS.trans indexS, idxT.trans indexT⟩
    · change 8 ≤ Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 54
      omega
    · change ActiveAccumulator a inspectedS 0 (power + d)
      simpa only [zero, Nat.add_zero] using nextS
    · change ActiveAccumulator b inspectedT 0 (power + d)
      simpa only [zero, Nat.add_zero] using nextT
    · simpa only [zero, if_true] using atS
    · simpa only [zero, if_true] using atT
  · let n : Fin 16 := ⟨d, digit_bound ..⟩
    obtain ⟨_, _, events, size, multiplyS, multiplyT, resS, resT, retS, retT, keptS, keptT⟩ :=
      multiply_public pub power n (by change 0 < d; omega) nextS nextT digitS digitT
        (by simpa only [if_neg zero] using atS) (by simpa only [if_neg zero] using atT)
        (imgS.wrapper_run prepS) (imgT.wrapper_run prepT)
    refine ⟨_, _, _, ?_, (Native.ofWrapper prepS).append multiplyS, (Native.ofWrapper shared).append multiplyT,
      resS, resT, retS, retT, keptS.trans (idxS.trans indexS), keptT.trans (idxT.trans indexT)⟩
    rw [List.length_append, size]
    change 8 + (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 46) ≤ _
    omega

end Crypto.BlsFpPow.RISCV64.Standard
