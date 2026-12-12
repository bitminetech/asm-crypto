import Proofs.BlsKeyValidatePoint.RISCVRetirement
import Proofs.BlsG1Uncompress.RISCVSailReplay
import Proofs.BlsG1InSubgroup.RISCVMixedRun

set_option maxRecDepth 18000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort

def restrictSchedule {P Q : Addr → Prop} (env : MemorySchedule P) (included : ∀ p, Q p → P p) :
    MemorySchedule Q :=
  ⟨env.advance, fun tick s p h => env.preserves tick s p (included p h)⟩

inductive Projection : (α : Type) → (Nat × LeanRV64D.instruction → Option α) →
    (α → Nat) → (α → CPU → CPU) → (α → CPU → List Access) → Prop where
  | aes : Projection Crypto.AES128CTR.RISCV64.Op aesInstruction Crypto.AES128CTR.RISCV64.Op.width
      Crypto.AES128CTR.RISCV64.Op.step Crypto.AES128CTR.RISCV64.Op.accesses
  | poly : Projection Crypto.Poly1305.RISCV64.Op polyInstruction Crypto.Poly1305.RISCV64.Op.width
      Crypto.Poly1305.RISCV64.Op.step Crypto.Poly1305.RISCV64.Op.accesses
  | exponent : Projection BlsFpPow.RISCV64.Op BlsFpPow.RISCV64.project BlsFpPow.RISCV64.Op.width
      BlsFpPow.RISCV64.Op.step BlsFpPow.RISCV64.Op.accesses
  | scalar : Projection X25519.Invert.RISCV64.Op X25519.Invert.RISCV64.callerInstruction
      X25519.Invert.RISCV64.Op.width X25519.Invert.RISCV64.Op.step X25519.Invert.RISCV64.Op.accesses

/-- A sequence of actual Sail instruction retirements under a single caller schedule. -/
inductive NativeRun {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : NativeRun env tick m s [] m s
  | segment {α : Type} {project : _ → Option α} {width : α → Nat} {apply : α → CPU → CPU}
      {observe : α → CPU → List Access}
      {tick : Nat} {m n final : Machine} {s t out : CPU} {first last : List (List Access)}
      (checked : Projection α project width apply observe)
      (here : OpSchedule project width apply observe env tick m s first n t)
      (rest : NativeRun env (tick + first.length) n t last final out) :
      NativeRun env tick m s (first ++ last) final out

theorem NativeRun.append {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {a b : List (List Access)}
    (head : NativeRun env tick m s a n t)
    (tail : NativeRun env (tick + a.length) n t b k u) :
    NativeRun env tick m s (a ++ b) k u := by
  induction head with
  | nil => exact tail
  | segment checked leg rest ih =>
    rw [List.append_assoc]
    exact .segment checked leg (ih (by simpa only [List.length_append, Nat.add_assoc] using tail))

theorem NativeRun.of_segment {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
    {α : Type} {project : _ → Option α} {width : α → Nat} {apply : α → CPU → CPU}
    {observe : α → CPU → List Access}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List (List Access)}
    (checked : Projection α project width apply observe)
    (run : OpSchedule project width apply observe (restrictSchedule env incl) tick m s es n t) :
    NativeRun env tick m s es n t := by
  have one : OpSchedule project width apply observe env tick m s es n t := by
    induction run with
    | nil => exact .nil _ _ _
    | cons decoded projection step _ ih => exact .cons decoded projection step ih
  simpa only [List.append_nil] using
    (NativeRun.segment checked one (NativeRun.nil (tick + es.length) n t))

theorem NativeRun.of_sqrt {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List (List Access)}
    (run : BlsFpSqrt.RISCV64.Standard.SailPath (restrictSchedule env incl) tick m s es n t) :
    NativeRun env tick m s es n t := by
  induction run with
  | done => exact .nil _ _ _
  | wrapper h _ ih => exact (of_segment .exponent h).append ih
  | product h _ ih => exact (of_segment .poly h).append ih

theorem NativeRun.of_parser {P : Addr → Prop} {scope : BorrowScope}
    {env : MemorySchedule P} {incl : ∀ p, scope.protected p → P p}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List (List Access)}
    (run : BlsG1Uncompress.RISCV64.SailReplay (restrictSchedule env incl) tick m s es n t) :
    NativeRun env tick m s es n t := by
  induction run with
  | nil => exact .nil _ _ _
  | scalar h _ ih => exact (of_segment .aes h).append ih
  | poly h _ ih => exact (of_segment .poly h).append ih
  | sqrt h _ ih => exact (of_sqrt h).append ih

theorem NativeRun.of_subgroup {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List (List Access)}
    (run : BlsG1InSubgroup.RISCV64.MixedRun (restrictSchedule env incl) tick m s es n t) :
    NativeRun env tick m s es n t := by
  induction run with
  | nil => exact .nil _ _ _
  | poly h _ ih => exact (of_segment .poly h).append ih
  | aes h _ ih => exact (of_segment .aes h).append ih
  | scalar h _ ih => exact (of_segment .scalar h).append ih

#print axioms NativeRun.of_parser
#print axioms NativeRun.of_subgroup

end Crypto.BlsKeyValidatePoint.RISCV64
