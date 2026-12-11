import Proofs.BlsG1InSubgroup.X86ScalarReplay
import Proofs.BlsG1InSubgroup.FixedRoundBridge

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1InSubgroup.Image
open Crypto.BlsG1Double (coordinates pointValue onCurve)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarResult)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (blsX Fp G1)

set_option maxRecDepth 16000

def scalarAddress (base : Val) : Val := base + BitVec.ofInt 64 x86ScalarDelta

def ScalarLiteralLoaded (base : Val) (s : Cpu) : Prop :=
  readLimbs s.mem (scalarAddress base) = ⟨0xD201000000010000#64,0,0,0⟩

theorem ScalarEntry.literal {adx again : Bool} {base : Val} {s t : Cpu}
    (entry : ScalarEntry adx again base s t) : t.regs.get .rsi = scalarAddress base := by
  cases adx <;> exact entry.scalar

private theorem scalar_limbs_congr {m n : Mem} {base : Val}
    (same : ∀ j < 32, m.read (base + BitVec.ofNat 64 j) = n.read (base + BitVec.ofNat 64 j)) :
    readLimbs m base = readLimbs n base := by
  have word (offset : Nat) (fits : offset + 8 ≤ 32) :
      m.readSize .q (base + BitVec.ofNat 64 offset) = n.readSize .q (base + BitVec.ofNat 64 offset) := by
    apply Mem.readN_congr
    intro j smaller
    change j < 8 at smaller
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)
  have h0 := word 0 (by decide)
  have h1 := word 8 (by decide)
  have h2 := word 16 (by decide)
  have h3 := word 24 (by decide)
  change m.readSize .q (base + 0#64) = _ at h0
  simp only [BitVec.add_zero] at h0
  unfold readLimbs
  rw [h0, h1, h2, h3]

theorem ScalarLiteralLoaded.preserved {adx : Bool} {base : Val} {s t : Cpu} {a : Authority}
    {events : List Crypto.X86_64.Event} (run : LinkedReplay (linkedFamily adx base) a s events t)
    (readonly : ∀ j < 32, ¬a.writable (scalarAddress base + BitVec.ofNat 64 j))
    (literal : ScalarLiteralLoaded base s) : ScalarLiteralLoaded base t :=
  (scalar_limbs_congr (fun j inside => run.keeps_unwritable _ (readonly j inside))).trans literal

theorem scalar_literal_value {adx again : Bool} {base : Val} {s t : Cpu}
    (entry : ScalarEntry adx again base s t) (literal : ScalarLiteralLoaded base t) :
    (readLimbs t.mem (t.regs.get .rsi)).value = blsX := by
  rw [entry.literal, show readLimbs t.mem (scalarAddress base) = _ from literal]
  decide +kernel

theorem scalar_pair_reference {adx : Bool} {base : Val} {s t out : Cpu} {p : G1 Fp}
    (entry : ScalarEntry adx true base s t) (literal : ScalarLiteralLoaded base t) (curve : onCurve p)
    (result : ScalarResult t out (scalarValue t (Crypto.BlsG1Mul.reference blsX p))) :
    ∃ q : G1 Fp, pointValue (byteView out.mem) (t.regs.get .rdx) = coordinates q ∧
      onCurve q ∧ comparison p q = G1.inSubgroup p := by
  have computed := result.value
  rw [scalarValue, scalar_literal_value entry literal] at computed
  exact ⟨_, computed,
    Crypto.BlsG1Mul.reference_on_curve blsX _ (Crypto.BlsG1Mul.reference_on_curve blsX _ curve),
    fixed_round_comparison p curve⟩

#print axioms ScalarLiteralLoaded.preserved
#print axioms scalar_pair_reference

end Crypto.BlsG1InSubgroup.X86_64
