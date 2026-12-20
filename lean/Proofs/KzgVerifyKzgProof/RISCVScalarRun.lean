import Proofs.KzgBlobToPoly.RISCVParserEffect
import Proofs.KzgFrFromBytes.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec)
open Crypto.Kzg.FrFromBytes.RISCV64 (multiplyBase imageRegion stackRegion radixRegion inputRegion
  outputRegion constantRegion Result finished rejection)

open Crypto.Kzg.BlobToPoly.RISCV64.Parser (Passing projected Trace ChildInvocation childScope restore_replay Effect digest_view cells_view_exclusive read_limbs_view)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Kzg.FrFromBytes.RISCV64 (Image stepBound encode)
open Crypto.Kzg.FrFromBytes (parse status)
open Crypto.Kzg.FrFromDigest (digestAt)

inductive Path (base : Addr) : CPU → List (List Access) → CPU → Prop
  | nil (s : CPU) : Path base s [] s
  | cons {s t out : CPU} {ops : List Op} {a b : List (List Access)} (image : Image)
      (block : Replay image.bytes (image.address base) s ops a t)
      (rest : Path base t b out) : Path base s (a ++ b) out

theorem Path.append {base : Addr} {s m t : CPU} {a b : List (List Access)}
    (one : Path base s a m) (other : Path base m b t) : Path base s (a ++ b) t := by
  induction one with
  | nil => exact other
  | cons image block _ ih =>
    rw [List.append_assoc]
    exact .cons image block (ih other)

theorem Path.single {base : Addr} {s t : CPU} {ops : List Op} {trace : List (List Access)} (i : Image)
    (block : Replay i.bytes (i.address base) s ops trace t) : Path base s trace t := by
  have path := Path.cons i block (.nil t)
  simpa only [List.append_nil] using path

structure Execution {base : Addr} {s : CPU} (h : Passing base s)
    (events : List (List Access)) (out : CPU) : Prop where
  path : Path base s events out
  trace : Trace (projected h) events
  bounded : events.length ≤ stepBound
  result : Result (projected h) (view (childScope base s) out)
  frame : ∀ p, ¬(childScope base s).exclusive p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5000000 in
theorem execute {base : Addr} {s : CPU} (h : Passing base s) :
    ∃ out events, Execution h events out := by
  let c := projected h
  let sc := childScope base s
  by_cases valid : c.valid
  · have ready := Crypto.Kzg.FrFromBytes.RISCV64.call_ready c valid
    obtain ⟨w, returned⟩ := ready.native_mul
    obtain ⟨a, b, d, child⟩ := Crypto.Kzg.FrFromBytes.RISCV64.accept_replay c valid ready w returned
    obtain ⟨early, first, earlyView, unchangedA⟩ := restore_replay (scope := sc) child.wrapper s rfl
    obtain ⟨mid, body, midView, unchangedB⟩ := restore_replay child.inner early earlyView
    obtain ⟨out, tail, lastView, unchangedD⟩ := restore_replay child.tail mid midView
    have path := ((Path.single .parser first).append (Path.single .multiply body)).append
      (Path.single .parser tail)
    have result := Crypto.Kzg.FrFromBytes.RISCV64.accept_result c valid ready child returned (BorrowAgreement.refl _ _)
    have budget : (a ++ b ++ d).length ≤ stepBound := by
      simp only [List.length_append, child.wrapper.event_count, child.inner.event_count, child.tail.event_count,
        stepBound, Nat.le_refl]
    exact ⟨out, _, path, .accept valid child, budget, lastView ▸ result,
      fun p away => (unchangedD p away).trans ((unchangedB p away).trans (unchangedA p away))⟩
  · obtain ⟨events, child⟩ := Crypto.Kzg.FrFromBytes.RISCV64.reject_replay c valid
    obtain ⟨out, replay, lastView, unchanged⟩ := restore_replay (scope := sc) child s rfl
    have result := Crypto.Kzg.FrFromBytes.RISCV64.reject_result c valid child (BorrowAgreement.refl _ _)
    have budget : events.length ≤ stepBound := by
      rw [child.event_count]
      decide +kernel
    exact ⟨out, _, Path.single .parser replay, .reject valid child, budget, lastView ▸ result, unchanged⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem Execution.effect {base : Addr} {s out : CPU} {events : List (List Access)}
    {h : Passing base s} (run : Execution h events out) : Effect s out := by
  let region := childScope base s
  have result := run.result
  have memory := result.bytes
  change (match parse (digestAt (restrictMem region s.mem) (s.reg 10#5)) with
    | some expected =>
      encode (readLimbs (restrictMem region out.mem) (outputRegion s).base) = expected
    | none => ∀ p, (outputRegion s).Contains p →
      (restrictMem region out.mem).cells p = (restrictMem region s.mem).cells p) at memory
  rw [digest_view] at memory
  refine ⟨?_, ?_, result.pc, result.sp, result.calleeSaved, result.fixed, ?_⟩
  · have supplied := result.status
    change out.reg 10#5 = status (digestAt (restrictMem region s.mem) (s.reg 10#5)) at supplied
    rwa [digest_view] at supplied
  · cases parsed : parse (digestAt s.mem (s.reg 10#5)) with
    | some expected =>
      rw [parsed, read_limbs_view] at memory
      exact memory
    | none =>
      rw [parsed] at memory
      intro p held
      have wrote : region.exclusive p := .inl held
      simpa only [cells_view_exclusive _ _ _ wrote] using memory p held
  · intro p awayStack awayOutput
    exact run.frame p (fun seen => seen.elim awayOutput awayStack)

theorem matched {base : Addr} {a b : ChildInvocation base}
    (same : Crypto.Kzg.FrFromBytes.RISCV64.SamePublic a b)
    {left right : List (List Access)} (one : Trace a left) (two : Trace b right) :
    left = right := by
  cases one with
  | accept ok trace =>
    cases two with
    | accept okB other => exact Crypto.Kzg.FrFromBytes.RISCV64.public_accept same ok okB trace other
    | reject noB _ => exact (noB ((Crypto.Kzg.FrFromBytes.RISCV64.public_valid same).mp ok)).elim
  | reject no trace =>
    cases two with
    | accept okB _ => exact (no ((Crypto.Kzg.FrFromBytes.RISCV64.public_valid same).mpr okB)).elim
    | reject noB other => exact Crypto.Kzg.FrFromBytes.RISCV64.public_reject same no noB trace other

#print axioms Path.append
#print axioms Path.single
#print axioms execute
#print axioms Execution.effect
#print axioms matched

end Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar
