import Proofs.BlsFpPow.X86StandardPublicProduct
import Proofs.BlsFpPow.X86StandardPublicControl

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 16000 in
theorem square_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (j : SquareSite) (power : Nat) (left : ActiveAccumulator a s (squareSource j) power) (right : ActiveAccumulator b t (squareSource j) power)
    (pcS : s.rip = base + BitVec.ofNat 64 (squareOffset j)) (pcT : t.rip = base + BitVec.ofNat 64 (squareOffset j))
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    Native false base a.authority s (squareEvents base j s) (squared base j s) ∧
      Native false base b.authority t (squareEvents base j s) (squared base j t) ∧
      ActiveAccumulator a (squared base j s) (squareDest j) (power * 2) ∧ ActiveAccumulator b (squared base j t) (squareDest j) (power * 2) ∧
      (squared base j s).rip = base + BitVec.ofNat 64 (squareOffset j + 17) ∧
      (squared base j t).rip = base + BitVec.ofNat 64 (squareOffset j + 17) ∧
      (squared base j s).regs.get .r12 = s.regs.get .r12 ∧ (squared base j t).regs.get .r12 = t.regs.get .r12 := by
  obtain ⟨runS, accS, retS, idxS, argsS, atS, inS⟩ := accumulator_square_exact a j power left pcS codeS childS
  obtain ⟨runT, accT, retT, idxT, argsT, atT, inT⟩ := accumulator_square_exact b j power right pcT codeT childT
  have front := square_args_public j (pcS.trans pcT.symm) argsS.active argsT.active
  have body := product_public (squareSite j) same argsS argsT atS atT inS inT
  have equal : squareEvents base j s = squareEvents base j t := by
    simp only [squareEvents, front, body]
  exact ⟨runS, equal.symm ▸ runT, accS, accT, retS, retT, idxS, idxT⟩

set_option maxRecDepth 16000 in
theorem multiply_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) {s t : Cpu}
    (power : Nat) (i : Fin 16) (positive : 0 < i.val) (left : Accumulator a s power) (right : Accumulator b t power)
    (digitS : s.regs.get .rax = BitVec.ofNat 64 i.val) (digitT : t.regs.get .rax = BitVec.ofNat 64 i.val)
    (pcS : s.rip = base + BitVec.ofNat 64 525) (pcT : t.rip = base + BitVec.ofNat 64 525)
    (codeS : loaded (instructions false) base s) (codeT : loaded (instructions false) base t)
    (childS : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (childT : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) t) :
    Native false base a.authority s (multiplyEvents base s) (multipliedByDigit base s) ∧
      Native false base b.authority t (multiplyEvents base s) (multipliedByDigit base t) ∧
      ActiveAccumulator a (multipliedByDigit base s) 1 (power + i.val) ∧
      ActiveAccumulator b (multipliedByDigit base t) 1 (power + i.val) ∧
      (multipliedByDigit base s).rip = base + 548#64 ∧
      (multipliedByDigit base t).rip = base + 548#64 ∧
      (multipliedByDigit base s).regs.get .r12 = s.regs.get .r12 ∧
      (multipliedByDigit base t).regs.get .r12 = t.regs.get .r12 := by
  obtain ⟨runS, accS, retS, idxS, argsS, atS, inS⟩ := accumulator_multiply_exact a power i positive left digitS pcS codeS childS
  obtain ⟨runT, accT, retT, idxT, argsT, atT, inT⟩ := accumulator_multiply_exact b power i positive right digitT pcT codeT childT
  have front := round_args_public (pcS.trans pcT.symm) argsS.active argsT.active
  have body := product_public 5 same argsS argsT atS atT inS inT
  have equal : multiplyEvents base s = multiplyEvents base t := by
    simp only [multiplyEvents, front, body]
  exact ⟨runS, equal.symm ▸ runT, accS, accT, retS, retT, idxS, idxT⟩

theorem square_count (base : Val) (j : SquareSite) (s : Cpu) :
    (squareEvents base j s).length = Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 4 := by
  simp only [squareEvents, List.length_append, observation_count, product_count]
  have setup : (squareArgs j).length = 3 := by fin_cases j <;> rfl
  omega

theorem multiply_count (base : Val) (s : Cpu) :
    (multiplyEvents base s).length = Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 5 := by
  simp only [multiplyEvents, List.length_append, observation_count, product_count]
  have setup : roundPointers.length = 4 := rfl
  omega

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
