import Proofs.BlsFpPow.X86StandardPublicRound

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem rounds_public {base : Val} {a b : Invocation false base} (same : SamePublic a b)
    (s t : Cpu) (power n : Nat) (fit : n ≤ 96) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + (if n = 0 then 651#64 else 430#64))
    (pcT : t.rip = base + (if n = 0 then 651#64 else 430#64))
    (idxS : 0 < n → s.regs.get .r12 = BitVec.ofNat 64 (n - 1))
    (idxT : 0 < n → t.regs.get .r12 = BitVec.ofNat 64 (n - 1))
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    ∃ outS outT events, events.length ≤ n * (5 * Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 57) ∧
      Native false base a.authority s events outS ∧ Native false base b.authority t events outT ∧
      outS.rip = base + 651#64 ∧ outT.rip = base + 651#64 ∧
      Accumulator a outS ((digitsFromHigh a.exponentWords.value n).foldl appendDigit power) ∧
      Accumulator b outT ((digitsFromHigh a.exponentWords.value n).foldl appendDigit power) := by
  induction n generalizing s t power with
  | zero => exact ⟨s, t, [], by decide, .done false base a.authority s, .done false base b.authority t, pcS, pcT, left, right⟩
  | succ n ih =>
    let i : Fin 96 := ⟨n, by omega⟩
    obtain ⟨midS, midT, _, stepSize, stepS, stepT, afterS, afterT, positionS, positionT, countS, countT⟩ :=
      round_step_public same i power left right (by simpa using pcS) (by simpa using pcT)
        (idxS (by omega)) (idxT (by omega)) codeS codeT childS childT
    obtain ⟨outS, outT, _, restSize, restS, restT, retS, retT, valueS, valueT⟩ :=
      ih midS midT (appendDigit power (digit a.exponentWords.value n)) (by omega)
        afterS afterT positionS positionT countS countT
        (stepS.keeps_code a.wrapperRights codeS) (stepT.keeps_code b.wrapperRights codeT)
        (stepS.keeps_code a.productRights childS) (stepT.keeps_code b.productRights childT)
    refine ⟨outS, outT, _, ?_, stepS.append restS, stepT.append restT, retS, retT, valueS, valueT⟩
    rw [List.length_append, Nat.succ_mul]
    omega

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
