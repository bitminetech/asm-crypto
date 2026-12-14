import Proofs.BlsFp2Sqrt.X86Imaginary

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.BlsFp6Mul (toFp toFp2 fromFp fromFp2)
open Crypto.BlsFpNeg (ofLE_words)
open EthLib.Cryptography.Bls (Fp Fp2)

def fieldInput (s : Cpu) : Fp2 := ⟨inputFp s 0, inputFp s 1⟩

theorem input_ref (s : Cpu) :
    toFp2 (EthLib.Base.ByteOrder.ofLE (inputValue s).c0, EthLib.Base.ByteOrder.ofLE (inputValue s).c1) = fieldInput s := by
  unfold inputValue
  change toFp2 (EthLib.Base.ByteOrder.ofLE (Crypto.BlsFpMul.X86_64.readLimbs s.mem (inputArea s).base).bytes,
    EthLib.Base.ByteOrder.ofLE (Crypto.BlsFpMul.X86_64.readLimbs s.mem ((inputArea s).base+48#64)).bytes) = _
  rw [ofLE_words, ofLE_words]
  have first : (coefficient s 0).base = (inputArea s).base := by
    change (inputArea s).base+0#64 = _
    rw [BitVec.add_zero]
  unfold fieldInput inputFp toFp2
  rw [first]
  rfl

theorem ref_value (s : Cpu) :
    reference (inputValue s) =
      if normTag s = 1#64 then
        some (if swapRoot s then (fromFp (imaginary s), fromFp (candidate s)) else (fromFp (candidate s), fromFp (imaginary s)))
      else none := by
  rw [← encode_schedule, input_ref]
  have model : fixedSchedule (fieldInput s) =
      if (normRoot s * normRoot s).beq (normInput s) then some (orientedRoot (deltaInput s) (candidate s) (imaginary s))
      else none := rfl
  rw [model]
  by_cases ok : (normRoot s * normRoot s).beq (normInput s) = true
  · simp only [ok, if_true, Option.map_some, normTag]
    unfold swapRoot orientedRoot
    by_cases direct : (candidate s * candidate s).beq (deltaInput s) = true <;>
      simp [direct, fromFp2]
  · simp [ok, normTag]

theorem accepted_tag (s : Cpu) : accepted s = (normTag s == 1#64) := by
  rw [accepted, ref_value]
  by_cases h : normTag s = 1#64 <;> simp [h]

theorem norm_tag_binary (s : Cpu) : normTag s = 1#64 ∨ normTag s = 0#64 := by
  unfold normTag
  split <;> simp

theorem norm_tag_public {base : Val} {c d : Invocation base} (pub : SamePublic c d) :
    normTag c.cpu = normTag d.cpu := by
  have same := pub.status
  rw [accepted_tag, accepted_tag] at same
  rcases norm_tag_binary c.cpu with a|a <;> rcases norm_tag_binary d.cpu with b|b <;> simp_all

end Crypto.BlsFp2Sqrt.X86_64
