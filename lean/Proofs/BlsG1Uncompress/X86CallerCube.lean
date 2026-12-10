import Proofs.BlsG1Uncompress.X86CallerProduct

set_option maxRecDepth 24000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpFromBytes (inputValue radixSquared)
open Crypto.BlsFpMul (referenceValue)
open EthLib.Base.ByteOrder (ofLE toLE)

def callerX (s : Cpu) : Nat :=
  referenceValue (inputValue (maskedCallerEncoded s)) radixSquared

theorem caller_x_bound (s : Cpu) : callerX s < Crypto.BlsFpNeg.modulus :=
  Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive

theorem caller_parser_accepted {base : Val} {s out : Cpu} (result : ParserRouteFacts base s out)
    (valid : inputValue (maskedCallerEncoded s) < Crypto.BlsFpNeg.modulus) :
    out.rip = base + 0x198#64 ∧ (readLimbs out.mem (out.regs.get .rsp)).value = callerX s := by
  refine ⟨?_, ?_⟩
  · rw [result.pc, parserRouteOffset, Crypto.BlsFpFromBytes.status_valid _ valid, if_pos rfl]; rfl
  · have bytes := result.value _ (Crypto.BlsFpFromBytes.reference_valid _ valid)
    have eq := congrArg ofLE bytes
    change ofLE (readLimbs out.mem (out.regs.get .rsp)).bytes = ofLE (toLE 48 (callerX s)) at eq
    rw [Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt] at eq
    · exact eq
    · exact lt_trans (caller_x_bound s) (by decide +kernel)

theorem caller_cube_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (validA : inputValue (maskedCallerEncoded a) < Crypto.BlsFpNeg.modulus) :
    ∃ u v events,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events u ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events v ∧
      CallerProductFacts base .cube a u (callerX a) (referenceValue (callerX a) (callerX a)) ∧
      CallerProductFacts base .cube b v (callerX b) (referenceValue (callerX b) (callerX b)) ∧ events.length ≤ 30302 := by
  obtain ⟨s, t, _, pa, pb, fa, fb, parseCount⟩ :=
    caller_parser_route_paired left right stackEq inputEq header encoded compressed finite
  have validB : inputValue (maskedCallerEncoded b) < Crypto.BlsFpNeg.modulus := by
    unfold maskedCallerEncoded at validA ⊢
    rwa [encoded] at validA
  obtain ⟨pcA, xA⟩ := caller_parser_accepted fa validA
  obtain ⟨pcB, xB⟩ := caller_parser_accepted fb validB
  have otherA : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 (CallerProduct.square.left))).value = callerX a := by
    simpa only [CallerProduct.left, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using xA
  have otherB : (readLimbs t.mem (t.regs.get .rsp + BitVec.ofNat 64 (CallerProduct.square.left))).value = callerX b := by
    simpa only [CallerProduct.left, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using xB
  obtain ⟨u, v, _, sa, sb, squareA, squareB, squareCount⟩ :=
    caller_product_paired .square left right pa pb pcA pcB fa.live fb.live fa.stack fb.stack stackEq
      fa.checkpoint fb.checkpoint
      xA xB otherA otherB (caller_x_bound a) (caller_x_bound b)
  obtain ⟨x, y, es, xa, xb, cubeA, cubeB, cubeCount⟩ := caller_product_paired .cube left right sa sb squareA.pc squareB.pc squareA.live squareB.live
    squareA.stack squareB.stack stackEq squareA.checkpoint squareB.checkpoint squareA.retained squareB.retained squareA.product squareB.product
    (caller_x_bound a) (caller_x_bound b)
  exact ⟨x, y, es, xa, xb, cubeA, cubeB, by omega⟩

end Crypto.BlsG1Uncompress.X86_64

