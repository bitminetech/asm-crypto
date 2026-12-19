import Proofs.BlsPairingCheck.ARMReady

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

open Crypto.BlsG1Affine.ARM64 in
structure G1Values (base : Word) (mem : Arm64.Memory) : Prop where
  exponentValue : (readWords mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (inverseBase base)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (inverseBase base)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (inverseBase base)).base = modulusWords
  inverseValue : mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (inverseBase base)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

open Crypto.BlsG1Affine.ARM64 in
structure G1Table (base : Word) (l : BlsPairingCheck.Layout) (area : Region) (m : Arm64.Memory) : Prop where
  alignedPC : base.toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (inverseBase base)).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (inverseBase base)).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (inverseBase base)).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (inverseBase base)).Valid
  code : ∀ p, internal l area p → ¬codeMember base p
  constant : ∀ p, internal l area p → ¬constantMember base p
  values : ∀ n : Arm64.Memory, (∀ p, constantMember base p → n.cells p = m.cells p) → G1Values base n

theorem ChildEntry.g1_call (h : ChildEntry start l i k .g1 s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid)
    (table : G1Table (g1Base start.pc) l (stack start).full (memory start))
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (reads : ∀ p, BlsG1Affine.ARM64.constantMember (g1Base start.pc) p → s.mem.canRead p 1 = true) :
    ∃ c : BlsG1Affine.ARM64.Invocation (g1Base start.pc), c.cpu = s := by
  have a : G1Args l i k s := h.args
  have g := h.g1_bounds hi hk
  have point := valid.1
  rw [← a.point] at point
  have w := table.values (memory s) (fun p hit => kept p (fun v => table.constant p v hit))
  exact ⟨⟨s,h.target,h.live,table.alignedPC,h.spAligned,h.link.symm ▸ h.returned,
    g.inputAligned,g.outputAligned,h.space (by change 1280 ≤ 3760;decide),g.input,g.output,
    g.separate,g.inputStack,g.outputStack,table.validCode,fun j => h.placed (.g1 j),
    table.exponentValid,table.exponentAligned,table.oneValid,table.modulusValid,
    (fun p hit => table.code p (h.g1_writes hk _ p hit)),
    (fun p hit => table.constant p (h.g1_writes hk _ p hit)),
    g.readInput,g.writeOutput,g.readStack,g.writeStack,reads,point,
    w.exponentValue,w.oneValue,w.modulusValue,w.inverseValue⟩,rfl⟩

open Crypto.BlsG2Affine.ARM64 in
structure G2Values (base : Word) (mem : Arm64.Memory) : Prop where
  exponentValue : (readWords mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base = modulusWords
  inverseAddValue : readWords mem (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).base = modulusWords
  inverseNegateValue : readWords mem (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).base = modulusWords
  squarePoolValue : ∀ op, readWords mem (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).base = modulusWords
  inverseValue : mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  mulPoolValue : readWords mem (mulPool base).base = modulusWords
  mulPoolInverse : mem.read64 ((mulPool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords mem (mulConstants base).base 12) = modulus * modulus

open Crypto.BlsG2Affine.ARM64 in
structure G2Table (base : Word) (l : BlsPairingCheck.Layout) (area : Region) (m : Arm64.Memory) : Prop where
  alignedPC : base.toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  mulPoolValid : (mulPool base).Valid
  validSquare : (mulConstants base).Valid
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).Valid
  squarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).Valid
  code : ∀ p, internal l area p → ¬codeMember base p
  constant : ∀ p, internal l area p → ¬constantMember base p
  values : ∀ n : Arm64.Memory, (∀ p, constantMember base p → n.cells p = m.cells p) → G2Values base n

theorem ChildEntry.g2_call (h : ChildEntry start l i k .g2 s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid)
    (table : G2Table (g2Base start.pc) l (stack start).full (memory start))
    (kept : Keeps l (stack start).full (memory start) (memory s))
    (reads : ∀ p, BlsG2Affine.ARM64.constantMember (g2Base start.pc) p → s.mem.canRead p 1 = true) :
    ∃ c : BlsG2Affine.ARM64.Invocation (g2Base start.pc), c.cpu = s := by
  have a : G2Args l i k s := h.args.1
  have g := h.g2_bounds hi hk
  have point := valid.2
  rw [← a.point] at point
  have w := table.values (memory s) (fun p hit => kept p (fun v => table.constant p v hit))
  exact ⟨⟨s,h.target,h.live,table.alignedPC,h.spAligned,h.link.symm ▸ h.returned,
    g.inputAligned,g.outputAligned,h.space (by change 1552 ≤ 3760;decide),g.input,g.output,
    g.separate,g.inputStack,g.outputStack,table.validCode,fun j => h.placed (.g2 j),
    table.mulPoolValid,table.validSquare,table.exponentValid,table.exponentAligned,table.oneValid,table.modulusValid,table.inverseAddValid,table.inverseNegateValid,table.squarePoolValid,
    (fun p hit => table.code p (h.g2_writes hk _ p hit)),
    (fun p hit => table.constant p (h.g2_writes hk _ p hit)),
    g.readInput,g.writeOutput,g.readStack,g.writeStack,reads,point,
    w.exponentValue,w.oneValue,w.modulusValue,w.inverseAddValue,w.inverseNegateValue,w.squarePoolValue,w.inverseValue,w.mulPoolValue,w.mulPoolInverse,w.squareValue⟩,rfl⟩

#print axioms ChildEntry.g1_call
#print axioms ChildEntry.g2_call

end Crypto.BlsPairingCheck.ARM64
