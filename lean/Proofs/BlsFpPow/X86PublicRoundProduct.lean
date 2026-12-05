import Proofs.BlsFpPow.X86PublicProduct
import Proofs.BlsFpPow.X86PublicControl

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 16000 in
theorem square_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (j : SquareSite) (power : Nat) (left : Accumulator a s power) (right : Accumulator b t power)
    (pcS : s.rip = base + BitVec.ofNat 64 (squareOffset j)) (pcT : t.rip = base + BitVec.ofNat 64 (squareOffset j))
    (codeS : loaded x86Instructions base s) (codeT : loaded x86Instructions base t)
    (childS : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s)
    (childT : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) t) :
    Native base a.authority s (squareEvents base j s) (squared base j s) ∧
      Native base b.authority t (squareEvents base j s) (squared base j t) ∧
      Accumulator a (squared base j s) (power * 2) ∧ Accumulator b (squared base j t) (power * 2) ∧
      (squared base j s).rip = base + BitVec.ofNat 64 (squareOffset j + 17) ∧
      (squared base j t).rip = base + BitVec.ofNat 64 (squareOffset j + 17) ∧
      (squared base j s).regs.get .r12 = s.regs.get .r12 ∧ (squared base j t).regs.get .r12 = t.regs.get .r12 := by
  obtain ⟨runS, accS, retS, idxS, argsS, atS, inS⟩ := accumulator_square_exact a j power left pcS codeS childS
  obtain ⟨runT, accT, retT, idxT, argsT, atT, inT⟩ := accumulator_square_exact b j power right pcT codeT childT
  have front := square_args_public (pcS.trans pcT.symm) argsS.active argsT.active
  have body := product_public (squareSite j) same argsS argsT atS atT inS inT
  have equal : squareEvents base j s = squareEvents base j t := by
    simp only [squareEvents, front, body]
  exact ⟨runS, equal.symm ▸ runT, accS, accT, retS, retT, idxS, idxT⟩

set_option maxRecDepth 16000 in
theorem multiply_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (power : Nat) (i : Fin 16) (left : Accumulator a s power) (right : Accumulator b t power)
    (digitS : s.regs.get .rax = BitVec.ofNat 64 i.val) (digitT : t.regs.get .rax = BitVec.ofNat 64 i.val)
    (pcS : s.rip = base + BitVec.ofNat 64 521) (pcT : t.rip = base + BitVec.ofNat 64 521)
    (codeS : loaded x86Instructions base s) (codeT : loaded x86Instructions base t)
    (childS : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s)
    (childT : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) t) :
    Native base a.authority s (multiplyEvents base s) (multipliedByDigit base s) ∧
      Native base b.authority t (multiplyEvents base s) (multipliedByDigit base t) ∧
      Accumulator a (multipliedByDigit base s) (power + i.val) ∧
      Accumulator b (multipliedByDigit base t) (power + i.val) ∧
      (multipliedByDigit base s).rip = base + 543#64 ∧
      (multipliedByDigit base t).rip = base + 543#64 ∧
      (multipliedByDigit base s).regs.get .r12 = s.regs.get .r12 ∧
      (multipliedByDigit base t).regs.get .r12 = t.regs.get .r12 := by
  obtain ⟨runS, accS, retS, idxS, argsS, atS, inS⟩ := accumulator_multiply_exact a power i left digitS pcS codeS childS
  obtain ⟨runT, accT, retT, idxT, argsT, atT, inT⟩ := accumulator_multiply_exact b power i right digitT pcT codeT childT
  have front := multiply_args_public (pcS.trans pcT.symm) argsS.active argsT.active
  have body := product_public 5 same argsS argsT atS atT inS inT
  have equal : multiplyEvents base s = multiplyEvents base t := by
    simp only [multiplyEvents, front, body]
  exact ⟨runS, equal.symm ▸ runT, accS, accT, retS, retT, idxS, idxT⟩

theorem square_count (base : Val) (j : SquareSite) (s : Cpu) :
    (squareEvents base j s).length = Crypto.BlsFpMul.X86_64.code.length + 4 := by
  simp only [squareEvents, List.length_append, observation_count, product_count]
  have setup : squareArgs.length = 3 := rfl
  omega

theorem multiply_count (base : Val) (s : Cpu) :
    (multiplyEvents base s).length = Crypto.BlsFpMul.X86_64.code.length + 5 := by
  simp only [multiplyEvents, List.length_append, observation_count, product_count]
  have setup : multiplyPointers.length = 4 := rfl
  omega

end Crypto.BlsFpPow.X86_64
