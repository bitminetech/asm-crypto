import Proofs.BlsFpPow.X86StandardPublicFront
import Proofs.BlsFpPow.X86PublicDigit

namespace Crypto.BlsFpPow.X86_64.Standard
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.BlsFpPow.X86_64 (DigitSite examine examine_effect digit_public)

theorem round_digit_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base}
    (same : SamePublic a b) {s t : Cpu} (i : Fin 96) (left : Accumulator a s power) (right : Accumulator b t power)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (indexT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (pcS : s.rip = base + 498#64) (pcT : t.rip = base + 498#64) (afterS : (roundExamined s).ms = none) (afterT : (roundExamined t).ms = none) :
    publicEvents roundExamine s = publicEvents roundExamine t := by
  obtain ⟨litS, _⟩ := exponent_available a left.frame i
  obtain ⟨litT, _⟩ := exponent_available b right.frame i
  have effectS := examine_effect s a.exponentWords.value i left.frame.active indexS litS
  have effectT := examine_effect t b.exponentWords.value i right.frame.active indexT litT
  have pc := pcS.trans pcT.symm
  have readyPC : (execute examine s).rip = (execute examine t).rip := by rw [effectS.2.2.1, effectT.2.2.1, pc]
  have targetS : canonical (s.rip + 27#64 + DigitSite.round.displacement) = true := by
    rw [pcS, BitVec.add_assoc, BitVec.add_assoc]
    exact (a.wrapperRights.code 547 (by cases accelerated <;> decide +kernel)).1
  have targetT : canonical (t.rip + 27#64 + DigitSite.round.displacement) = true := by
    rw [pcT, BitVec.add_assoc, BitVec.add_assoc]
    exact (b.wrapperRights.code 547 (by cases accelerated <;> decide +kernel)).1
  have oldLiveS := (Crypto.BlsFpPow.X86_64.examine_branch DigitSite.round s a.exponentWords.value i left.frame.active indexS litS targetS).2.2.1
  have oldLiveT := (Crypto.BlsFpPow.X86_64.examine_branch DigitSite.round t b.exponentWords.value i right.frame.active indexT litT targetT).2.2.1
  have pointer := left.frame.exponent.trans (same.exponent.trans right.frame.exponent.symm)
  have old := digit_public DigitSite.round i left.frame.active right.frame.active indexS indexT pc pointer oldLiveS oldLiveT
  have prefixEvents : publicEvents examine s = publicEvents examine t := by
    have sliced := congrArg (List.take 7) old
    simpa [DigitSite.code, publicEvents_append, observation_count, examine] using sliced
  rw [roundExamine, publicEvents_append, publicEvents_append, prefixEvents]
  have emptyS : Crypto.Poly1305.X86_64.localAccesses (execute examine s) roundBranch = some [] := rfl
  have emptyT : Crypto.Poly1305.X86_64.localAccesses (execute examine t) roundBranch = some [] := rfl
  simp only [publicEvents, emptyS, emptyT, Option.getD_some, readyPC]

end Crypto.BlsFpPow.X86_64.Standard
