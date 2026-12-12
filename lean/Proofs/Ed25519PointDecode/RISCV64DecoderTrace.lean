import Proofs.Ed25519PointDecode.RISCV64PhaseData

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access)
open EthLib.Base.ByteOrder (toLE)
open PointEncode (Encoding)

def finishParts (result : Option Encoding) : List Part :=
  if result.isSome then successParts else [.control .reject]

def afterRootParts (y : Encoding) (bit : Nat) (choice : Option (Bool × Encoding)) : List Part :=
  match choice with
  | none => rootTestParts y ++ [.control .reject]
  | some (corrected, raw) =>
    rootFinishParts y corrected ++ signParts bit (freeze raw) ++ finishParts (signCalls bit (freeze raw))

def afterPrefixParts (n : Nat) : List Part :=
  let ordinate := toLE 32 (n % 2^255)
  afterRootParts ordinate (n / 2^255) (selectedRoot ordinate)

def DecoderObservations (base : Addr) (s : CPU) (events : List (List Access)) : Prop :=
  if PointEncode.prime ≤ canonicalInteger s % 2^255 then
    PublicTrace base s ([.control .entry] ++ originalGuard s ++ [.control .reject]) events
  else
    ∃ early tail, events = early ++ tail ∧ CandidateTrace base s early ∧
      PublicTrace base s (afterPrefixParts (canonicalInteger s)) tail

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5
  encoding : canonicalInteger s = canonicalInteger t

set_option maxRecDepth 16000 in
attribute [local irreducible] afterPrefixParts canonicalInteger in
theorem DecoderObservations.paired {base : Addr} {s t : CPU} {scopeA scopeB : BorrowScope}
    {a b : List (List Access)} (first : DecoderObservations base s a) (second : DecoderObservations base t b)
    (left : RangeInvocation base scopeA s) (right : RangeInvocation base scopeB t)
    (same : SamePublic s t) : a = b := by
  have guards := originalGuard_paired left right same.encoding
  unfold DecoderObservations at first second
  rw [← same.encoding] at second
  by_cases invalid : PointEncode.prime ≤ canonicalInteger s % 2^255
  · rw [if_pos invalid] at first second
    rw [← guards] at second
    exact first.paired second same.stack same.input same.output
  · rw [if_neg invalid] at first second
    obtain ⟨early, tail, eq, entry, finish⟩ := first
    obtain ⟨early', tail', eq', entry', finish'⟩ := second
    rw [eq, eq', entry.paired entry' left right same.stack same.input same.output same.encoding,
      finish.paired finish' same.stack same.input same.output]

set_option maxRecDepth 16000 in
attribute [local irreducible] signCalls freeze selectedRoot canonicalInteger in
theorem afterPrefix_none {s : CPU}
    (root : selectedRoot (toLE 32 (canonicalInteger s % 2^255)) = none) :
    afterPrefixParts (canonicalInteger s) =
      rootTestParts (toLE 32 (canonicalInteger s % 2^255)) ++ [.control .reject] :=
  congrArg (afterRootParts _ _) root

set_option maxRecDepth 16000 in
attribute [local irreducible] signCalls freeze selectedRoot canonicalInteger in
theorem afterPrefix_some {s : CPU} {corrected : Bool} {raw : Encoding} {result : Option Encoding}
    (root : selectedRoot (toLE 32 (canonicalInteger s % 2^255)) = some (corrected, raw))
    (sign : signCalls (canonicalInteger s / 2^255) (freeze raw) = result) :
    afterPrefixParts (canonicalInteger s) =
      rootFinishParts (toLE 32 (canonicalInteger s % 2^255)) corrected ++
        signParts (canonicalInteger s / 2^255) (freeze raw) ++ finishParts result := by
  calc
    _ = afterRootParts (toLE 32 (canonicalInteger s % 2^255)) (canonicalInteger s / 2^255)
        (some (corrected, raw)) := congrArg (afterRootParts _ _) root
    _ = _ := congrArg (fun outcome =>
      rootFinishParts (toLE 32 (canonicalInteger s % 2^255)) corrected ++
        signParts (canonicalInteger s / 2^255) (freeze raw) ++ finishParts outcome) sign

end Crypto.Ed25519.PointDecode.RISCV64
