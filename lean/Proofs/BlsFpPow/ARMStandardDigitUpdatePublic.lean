import Proofs.BlsFpPow.ARMStandardDigitUpdateExact
import Proofs.BlsFpPow.ARMStandardCopyPublic

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem digit_update_paired {base : Word} {c d : Invocation base} {s t : State} (digit : Fin 16)
    (nonzero : 0 < digit.val) (workS : WorkingMemory c s) (workT : WorkingMemory d t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (pcS : s.pc = base + 368#64) (pcT : t.pc = base + 368#64)
    (indexS : s.readReg64 .x22 = BitVec.ofNat 64 digit.val) (indexT : t.readReg64 .x22 = BitVec.ofNat 64 digit.val)
    (a b : Fp) (n : Nat)
    (accS : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (accT : (readWords t.mem (slot d.cpu 0).base).value = powerValue b n)
    (selectedS : (readWords s.mem (slot c.cpu (tableSlot digit)).base).value = powerValue a digit.val)
    (selectedT : (readWords t.mem (slot d.cpu (tableSlot digit)).base).value = powerValue b digit.val)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 471 ∧ LinkedExecution (imageAt base) s events (scratchResult (digitResult s)) ∧
      LinkedExecution (imageAt base) t events (scratchResult (digitResult t)) := by
  obtain ⟨early, earlyCount, one, two⟩ := digit_product_paired digit nonzero workS workT liveS liveT pcS pcT
    indexS indexT a b selectedS selectedT codeS codeT mulS mulT stack
  obtain ⟨_, _, _, _, retS, _, activeS, workingS, wcodeS, pcodeS, _⟩ :=
    digit_product_exact c digit nonzero workS liveS pcS indexS codeS mulS a n accS selectedS
  obtain ⟨_, _, _, _, retT, _, activeT, workingT, wcodeT, pcodeT, _⟩ :=
    digit_product_exact d digit nonzero workT liveT pcT indexT codeT mulT b n accT selectedT
  have midPCs : (digitResult s).pc = base + 396#64 := by rw [retS, pcS]; bv_omega
  have midPCt : (digitResult t).pc = base + 396#64 := by rw [retT, pcT]; bv_omega
  obtain ⟨late, lateCount, three, four⟩ := scratch_copy_paired workingS workingT activeS activeT midPCs midPCt
    wcodeS wcodeT pcodeS pcodeT stack
  refine ⟨early ++ late, ?_, one.append three, two.append four⟩
  rw [List.length_append, earlyCount, lateCount]

end Crypto.BlsFpPow.ARM64.Standard
