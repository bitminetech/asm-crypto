import Proofs.KzgBlobToPoly.X86Parser
import Proofs.KzgFrFromBytes.X86Trace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Scalar

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrFromDigest.X86_64 (stack wideStack)
open Crypto.Kzg.FrFromBytes.X86_64

open Crypto.Kzg.BlobToPoly.X86_64.Parser (Passing projected Trace idle)

private theorem idle_replay {base : Val} {auth : Authority} {region : BorrowScope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule base auth (idle region) tick s events out) :
    Crypto.Kzg.FrFromBytes.X86_64.LinkedReplay base auth s events out := by
  have same (u : Cpu) : ({u with mem := (idle region).memory 0 u} : Cpu) = u := by cases u; rfl
  induction run with
  | nil => exact .nil _
  | @step tick s t which op events data live got kind observes grants later ih =>
    change Crypto.X86_64.FieldReplay.fetch _ _ _ {s with mem := (idle region).memory 0 s} = some op at got
    rw [same s] at got
    change Crypto.Kzg.FrFromBytes.X86_64.LinkedReplay base auth
      (step op {s with mem := (idle region).memory 0 s}) events t at ih
    rw [same s] at ih
    exact .step live got kind observes grants ih

structure Execution {base : Val} {s : Cpu} {auth : Authority} (h : Passing base s auth)
    (events : List Event) (out : Cpu) : Prop where
  path : Crypto.Kzg.FrFromBytes.X86_64.LinkedReplay base (projected h).authority s events out
  trace : Trace (projected h) events
  bounded : events.length ≤ stepBound
  result : Result (projected h) out
  frame : ∀ p, ¬(scope base s).exclusive p → out.mem.read p = s.mem.read p

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
theorem execute {base : Val} {s : Cpu} {auth : Authority} (h : Passing base s auth) :
    ∃ out events, Execution h events out := by
  let c := projected h
  let env := idle (scope base s)
  have lift {out : Cpu} {events : List Event}
      (ran : LinkedSchedule base c.authority env 0 c.cpu events out)
      (trace : Trace c events) (budget : events.length ≤ stepBound) (result : Result c out) :
      Execution h events out := by
    have raw := idle_replay ran
    exact ⟨raw, trace, budget, result,
      fun p away => raw.keeps_unwritable p (fun hit => away hit.2)⟩
  by_cases valid : c.valid
  · obtain ⟨out, a, b, d, e, path, ran, budget, result, _⟩ := run_accept c valid env
    exact ⟨out, _, lift ran (.accept valid path) budget result⟩
  · obtain ⟨out, a, b, path, ran, budget, result, _⟩ := run_reject c valid env
    exact ⟨out, _, lift ran (.reject valid path) budget result⟩

theorem matched {base : Val} {a b : Crypto.Kzg.FrFromBytes.X86_64.Invocation base}
    (same : Crypto.Kzg.FrFromBytes.X86_64.SamePublic a b)
    {left right : List Event} (one : Trace a left) (two : Trace b right) :
    left = right := by
  cases one with
  | accept ok trace =>
    cases two with
    | accept okB other => exact Crypto.Kzg.FrFromBytes.X86_64.public_accept same ok okB trace other
    | reject noB _ => exact (noB ((Crypto.Kzg.FrFromBytes.X86_64.public_valid same).mp ok)).elim
  | reject no trace =>
    cases two with
    | accept okB _ => exact (no ((Crypto.Kzg.FrFromBytes.X86_64.public_valid same).mpr okB)).elim
    | reject noB other => exact Crypto.Kzg.FrFromBytes.X86_64.public_reject same no noB trace other

#print axioms execute
#print axioms matched

end Crypto.Kzg.VerifyKzgProof.X86_64.Scalar
