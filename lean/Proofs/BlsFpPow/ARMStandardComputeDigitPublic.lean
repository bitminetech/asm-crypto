import Proofs.BlsFpPow.ARMStandardComputeDigitExact
import Proofs.BlsFpPow.ARMStandardDigitUpdatePublic
import Proofs.BlsFpPow.ARMStandardDigitPublic

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (inspect Inspected EncodedExponent exponentAddress)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem compute_digit_paired {base : Word} {c d : Invocation base} {s t : State} (i : Fin 96)
    (workS : WorkingMemory c s) (workT : WorkingMemory d t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 344#64) (pcT : t.pc = base + 344#64)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (addrS : s.readReg64 .x20 = (exponentArea c.cpu).base) (addrT : t.readReg64 .x20 = (exponentArea d.cpu).base)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (a b : Fp) (n : Nat)
    (accS : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (accT : (readWords t.mem (slot d.cpu 0).base).value = powerValue b n)
    (tableS : ∀ j : Fin 16, 0 < j.val → (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (tableT : ∀ j : Fin 16, 0 < j.val → (readWords t.mem (slot d.cpu (tableSlot j)).base).value = powerValue b j.val)
    (stack : c.cpu.sp = d.cpu.sp) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value) :
    ∃ events, events.length ≤ 477 ∧ LinkedExecution (imageAt base) s events (digitComputeResult c s i) ∧
      LinkedExecution (imageAt base) t events (digitComputeResult d t i) := by
  let value := digit c.exponentWords.value i.val
  let bs := execute DigitSite.round.test (runDecoded inspect s)
  let bt := execute DigitSite.round.test (runDecoded inspect t)
  have inputS := (exponent_available c workS addrS).atDigit i
  have inputT := (exponent_available d workT addrT).atDigit i
  have inputTprime : t.mem.read64 (exponentAddress t i.val) = exponentWord c.exponentWords.value (i.val / 16) := by
    rw [exponent]; exact inputT.2
  have sameStack : s.sp = t.sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have shared : DigitPublic s t i := ⟨sameStack, addrS.trans (address.trans addrT.symm), indexS, indexT⟩
  obtain ⟨early, count, one, two⟩ := DigitSite.round.paired c.exponentWords.value i pcS pcT codeS codeT shared
    liveS liveT inputS.1 inputT.1 inputS.2 inputTprime
  obtain ⟨_, _, effectS, jumpS, memoryS, spS, activeS⟩ := DigitSite.round.path c.exponentWords.value i pcS codeS liveS indexS inputS.1 inputS.2
  obtain ⟨_, _, effectT, jumpT, memoryT, spT, activeT⟩ := DigitSite.round.path d.exponentWords.value i pcT codeT liveT indexT inputT.1 inputT.2
  have workBs := workS.move memoryS spS
  have workBt := workT.move memoryT spT
  by_cases zero : value = 0
  · have rs : digitComputeResult c s i = bs := if_pos zero
    have rt : digitComputeResult d t i = bt := if_pos (by rw [← exponent]; exact zero)
    rw [rs, rt]
    exact ⟨early, by omega, one, two⟩
  · change digit c.exponentWords.value i.val ≠ 0 at zero
    let chosen : Fin 16 := ⟨value, digit_bound _ _⟩
    have pos : 0 < chosen.val := Nat.pos_of_ne_zero zero
    have atS : bs.pc = base + 368#64 := by simpa only [DigitSite.next, zero, if_false] using jumpS
    have atT : bt.pc = base + 368#64 := by simpa only [← exponent, DigitSite.next, zero, if_false] using jumpT
    have ds : bs.readReg64 .x22 = BitVec.ofNat 64 chosen.val := (digit_test_reg _ .x22).trans effectS.value
    have dt : bt.readReg64 .x22 = BitVec.ofNat 64 chosen.val := by
      change bt.readReg64 .x22 = BitVec.ofNat 64 (digit c.exponentWords.value i.val)
      rw [exponent]
      exact (digit_test_reg _ .x22).trans effectT.value
    obtain ⟨late, lateCount, three, four⟩ := digit_update_paired chosen pos workBs workBt (activeS.trans liveS) (activeT.trans liveT)
      atS atT ds dt a b n (by rw [memoryS]; exact accS) (by rw [memoryT]; exact accT)
      (by rw [memoryS]; exact tableS chosen pos) (by rw [memoryT]; exact tableT chosen pos)
      (one.keeps_code codeS) (two.keeps_code codeT) (one.keeps_code mulS) (two.keeps_code mulT) stack
    have rs : digitComputeResult c s i = scratchResult (digitResult bs) := if_neg zero
    have rt : digitComputeResult d t i = scratchResult (digitResult bt) := if_neg (by rw [← exponent]; exact zero)
    rw [rs, rt]
    refine ⟨early ++ late, ?_, one.append three, two.append four⟩
    rw [List.length_append, count, lateCount]

end Crypto.BlsFpPow.ARM64.Standard
