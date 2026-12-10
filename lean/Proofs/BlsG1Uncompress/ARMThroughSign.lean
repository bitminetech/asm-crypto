import Proofs.BlsG1Uncompress.ARMThroughRoot
import Proofs.BlsG1Uncompress.ARMSign
import Proofs.BlsG1Uncompress.ARMStatusBranch

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

theorem root_canonical {input root : Nat}
    (accepted : BlsFpSqrt.reference input = some root) : root < modulus := by
  unfold BlsFpSqrt.reference at accepted
  cases square : EthLib.Cryptography.Bls.Fp.sqrt (BlsFp6Mul.toFp input) with
  | error _ =>
    rw [square] at accepted
    change (none : Option Nat) = some root at accepted
    cases accepted
  | ok r =>
    rw [square] at accepted
    change some (BlsFp6Mul.fromFp r) = some root at accepted
    have value := Option.some.inj accepted
    rw [← value]
    exact BlsFpSqrt.fromFp_canonical r

structure ThroughSign (base : Address) (origin out : State) (x : FieldElement) (root : Nat) : Prop where
  cursor : Cursor base origin out (CallSite.sign.offset + 4)
  context : Context base origin out
  value : out.mem.read64 (signArea origin).base = BlsFpSignBit.reference (toLE 48 root)
  xBytes : (readWords out.mem (xArea origin).base).bytes = x
  yBytes : (readWords out.mem (yArea origin).base).bytes = toLE 48 root
  saved : ∀ p, (saveArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → out.mem.cells p = origin.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem through_sign {base : Address} (c : Invocation base) {x : FieldElement} {root : Nat}
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (decoded : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x)
    (accepted : rootReference x = some root) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ ThroughSign base c.cpu out x root := by
  obtain ⟨pre, _, rootRun, result⟩ := through_root c compressed finite decoded
  have status : pre.readReg64 .x0 = 0#64 := by
    rw [result.status, accepted]
    rfl
  let entry := execute StatusSite.sqrt.branch pre
  have branch := test_status .sqrt result.cursor result.context
  have enter : Cursor base c.cpu entry CallSite.sign.start := by
    have next := branch.2.1
    rw [status] at next
    exact next
  have mem := branch.2.2
  have same (p : Address) : entry.mem.cells p = pre.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) mem
  have context := result.context.advance branch.1 (fun p _ => same p) (fun p _ => same p)
  have bytes : (readWords entry.mem (yArea c.cpu).base).bytes = toLE 48 root := by
    rw [mem, result.yBytes root accepted]
  have canonical : (readWords entry.mem (yArea c.cpu).base).value < modulus := by
    have h := root_canonical accepted
    have fits : modulus < 256 ^ 48 := by decide +kernel
    rw [← ofLE_words, bytes, ofLE_toLE, Nat.mod_eq_of_lt (h.trans fits)]
    exact h
  obtain ⟨out, _, call, signed⟩ := sign_call c enter context canonical
  have keep (p : Address) (outside : ¬(frame c.cpu).Contains p) : out.mem.cells p = entry.mem.cells p :=
    signed.frame p (fun h => outside (local_inside c 816 320 (by decide) h))
      (fun h => outside (local_inside c 1328 8 (by decide) h))
  have final := context.advance call
    (fun p h => keep p (fun hit => c.separated p (.inr hit) (.inl h)))
    (fun p ⟨kind, h⟩ => keep p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, h⟩))))
  refine ⟨out, _, (rootRun.append branch.1).append call,
    ⟨signed.cursor, final, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [signed.value, bytes]
  · have words : readWords out.mem (xArea c.cpu).base = readWords pre.mem (xArea c.cpu).base := by
      apply words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
      intro p held
      exact (signed.frame p
        (fun h => local_disjoint c 816 320 1136 48 (by decide) (by decide) p ⟨h, held⟩)
        (fun h => local_disjoint c 1136 48 1328 8 (by decide) (by decide) p ⟨held, h⟩)).trans (same p)
    rw [words, result.xBytes]
  · have words : readWords out.mem (yArea c.cpu).base = readWords pre.mem (yArea c.cpu).base := by
      apply words_of_same_cells (yArea c.cpu) (local_valid c 1184 48 (by decide)) (Nat.le_refl 48)
      intro p held
      exact (signed.frame p
        (fun h => local_disjoint c 816 320 1184 48 (by decide) (by decide) p ⟨h, held⟩)
        (fun h => local_disjoint c 1184 48 1328 8 (by decide) (by decide) p ⟨held, h⟩)).trans (same p)
    rw [words, result.yBytes root accepted]
  · intro p held
    have unchanged := signed.frame p
      (fun h => local_disjoint c 816 320 1344 96 (by decide) (by decide) p ⟨h, held⟩)
      (fun h => local_disjoint c 1328 8 1344 96 (by decide) (by decide) p ⟨h, held⟩)
    exact unchanged.trans ((same p).trans (result.saved p held))
  · intro p outside
    exact (keep p outside).trans ((same p).trans (result.frame p outside))

end Crypto.BlsG1Uncompress.ARM64
