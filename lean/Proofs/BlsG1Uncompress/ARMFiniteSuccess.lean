import Proofs.BlsG1Uncompress.ARMNegation
import Proofs.BlsG1Uncompress.ARMFiniteStore

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)

def selectedY (origin : State) (root : Nat) : FieldElement :=
  let y := toLE 48 root
  if BlsFpSignBit.reference y = BitVec.ofNat 64 ((wireHeader origin).getLsbD 5).toNat then y
  else toLE 48 (BlsFpNeg.reference y)

structure ChosenRoot (base : Address) (origin before out : State) (root : Nat) : Prop where
  cursor : Cursor base origin out 0x19c
  context : Context base origin out
  yBytes : (readWords out.mem (yArea origin).base).bytes = selectedY origin root
  frame : ∀ p, ¬(yArea origin).Contains p → ¬(rhsArea origin).Contains p → out.mem.cells p = before.mem.cells p

attribute [local irreducible] runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem select_root {base : Address} (c : Invocation base) {s : State} {x : FieldElement} {root : Nat}
    (sign : ThroughSign base c.cpu s x root) (canonical : root < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ ChosenRoot base c.cpu s out root := by
  let mid := runDecoded compareSign s
  obtain ⟨_, cmp, cur, mem⟩ := choose_sign c sign.cursor sign.context
  have same (p : Address) : mid.mem.cells p = s.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) mem
  have ctx := sign.context.advance cmp (fun p _ => same p) (fun p _ => same p)
  have choice := sign_branch_value sign.cursor root sign.value
  by_cases matched : BlsFpSignBit.reference (toLE 48 root) = BitVec.ofNat 64 ((wireHeader c.cpu).getLsbD 5).toNat
  · have equal : signBranch s = true := choice.trans (beq_iff_eq.mpr matched)
    rw [equal, if_pos rfl] at cur
    refine ⟨mid, _, cmp, ⟨cur, ctx, ?_, fun p _ _ => same p⟩⟩
    rw [mem, sign.yBytes, selectedY, if_pos matched]
  · have different : signBranch s = false := by
      rw [choice]
      exact Bool.eq_false_of_not_eq_true (fun h => matched (eq_of_beq h))
    rw [different, if_neg Bool.false_ne_true] at cur
    have yBytes : (readWords mid.mem (yArea c.cpu).base).bytes = toLE 48 root := by
      rw [mem, sign.yBytes]
    have small : (readWords mid.mem (yArea c.cpu).base).value < modulus := by
      rw [← ofLE_words, yBytes, ofLE_toLE, Nat.mod_eq_of_lt
        (canonical.trans (by decide +kernel : modulus < 256 ^ 48))]
      exact canonical
    obtain ⟨prepared, copy, copied⟩ := prepare_neg_copy c cur ctx
    have rhsSmall : (readWords prepared.mem (rhsArea c.cpu).base).value < modulus := by
      rw [copied.value]
      exact small
    obtain ⟨out, _, neg, result⟩ := negate_y c copied.cursor copied.context rhsSmall
    have final := copied.context.advance neg
      (fun p h => result.frame p (fun hit => c.separated p
        (.inr (local_inside c 1184 48 (by decide) hit)) (.inl h)))
      (fun p ⟨kind, h⟩ => result.frame p (fun hit => c.separated p
        (.inr (local_inside c 1184 48 (by decide) hit)) (.inr (.inr ⟨kind, h⟩))))
    refine ⟨out, _, (cmp.append copy).append neg, ⟨result.cursor, final, ?_, ?_⟩⟩
    · rw [result.yBytes, copied.value, yBytes, selectedY, if_neg matched]
    · intro p outside rhsAway
      exact (result.frame p outside).trans ((copied.frame p rhsAway).trans (same p))

structure FiniteResult {base : Address} (c : Invocation base) (out : State) (x : FieldElement) (root : Nat) : Prop where
  value : out.readReg64 .x0 = 0#64
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  live : out.status = .Running
  xBytes : (readWords out.mem (output c.cpu).base).bytes = x
  yBytes : (readWords out.mem ((output c.cpu).base + 48#64)).bytes = selectedY c.cpu root
  zBytes : (readWords out.mem ((output c.cpu).base + 96#64)).bytes = toLE 48 (2 ^ 384 % modulus)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4300000 in
theorem accept_finite {base : Address} (c : Invocation base) {x : FieldElement} {root : Nat}
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (decoded : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x)
    (accepted : rootReference x = some root) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ FiniteResult c out x root := by
  obtain ⟨signed, _, toSign, sign⟩ := through_sign c compressed finite decoded accepted
  obtain ⟨chosen, _, select, corrected⟩ := select_root c sign (root_canonical accepted)
  obtain ⟨stored, _, emit, point⟩ := store_finite c corrected.cursor corrected.context
  have keepSaved (p : Address) (inSave : (saveArea c.cpu).Contains p) :
      stored.mem.cells p = (frameMem c.cpu 96#64).cells p := by
    have awayOutput : ¬(output c.cpu).Contains p :=
      fun h => c.stackOutput p ⟨local_inside c 1344 96 (by decide) inSave, h⟩
    have awayZ : ¬(zArea c.cpu).Contains p :=
      fun h => local_disjoint c 1232 48 1344 96 (by decide) (by decide) p ⟨h, inSave⟩
    have awayY : ¬(yArea c.cpu).Contains p :=
      fun h => local_disjoint c 1184 48 1344 96 (by decide) (by decide) p ⟨h, inSave⟩
    exact (point.preserved p awayOutput awayZ).trans ((corrected.frame p awayY (fun h => local_disjoint c 1280 48 1344 96 (by decide) (by decide) p ⟨h, inSave⟩)).trans (sign.saved p inSave))
  obtain ⟨_, leave, returned⟩ := exit_call c .success point.cursor point.context keepSaved
  have xUnchanged := words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
    (fun p h => corrected.frame p
      (fun hit => local_disjoint c 1136 48 1184 48 (by decide) (by decide) p ⟨h, hit⟩)
      (fun hit => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p ⟨h, hit⟩))
  refine ⟨_, _, ((toSign.append select).append emit).append leave,
    ⟨returned.value, returned.pc, returned.stack, returned.saved, returned.live, ?_, ?_, ?_, ?_⟩⟩
  · rw [returned.memory, point.x, xUnchanged, sign.xBytes]
  · rw [returned.memory, point.y, corrected.yBytes]
  · rw [returned.memory, point.z]
  · intro p outside frameAway
    rw [returned.memory]
    refine (point.preserved p frameAway (fun h => outside (local_inside c 1232 48 (by decide) h))).trans ?_
    exact (corrected.frame p (fun h => outside (local_inside c 1184 48 (by decide) h))
      (fun h => outside (local_inside c 1280 48 (by decide) h))).trans (sign.frame p outside)

end Crypto.BlsG1Uncompress.ARM64
