import Proofs.BlsMillerDouble.RISCVSite

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 4800000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Stage Layout Walk)
open Crypto.BlsMiller.RISCV64 (Path count events_count)
open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def lengthOf : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,site) :: tail => (prelude stage site).length + count stage.op + lengthOf tail

variable {start other s out : CPU} {l : Layout} {own off : Nat}
  {plan : List (Stage × Nat)} {es : List (List Access)}

structure Sequence (start : CPU) (plan : List (Stage × Nat)) (s : CPU)
    (es : List (List Access)) (out : CPU) : Prop where
  path : Path false start s es out
  count : es.length = lengthOf plan
  retained : ∀ i : Fin 13, i.val ≠ 0 →
    out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4

theorem sequence_of (w : Walk (machine start l own) plan off s es out) :
    Sequence start plan s es out := by
  induction w with
  | nil => exact ⟨.nil _,rfl,fun _ _ => rfl,rfl,rfl⟩
  | @cons stage off site tail a b c first rest _ _ step _ ih =>
    change Site start l own stage site a first b at step
    refine ⟨step.path.append ih.path,?_,fun i h => (ih.retained i h).trans (step.retained i h),
      ih.platform.1.trans step.platform.1,ih.platform.2.trans step.platform.2⟩
    rw [List.length_append,ih.count,step.record,List.length_append,
      observations_length,events_count,lengthOf]

theorem walk_public {t final : CPU} {fs : List (List Access)} (pc : start.pc = other.pc)
    (one : Walk (machine start l own) plan off s es out)
    (two : Walk (machine other l own) plan off t fs final) : es = fs := by
  induction one generalizing t fs final with
  | nil => cases two; rfl
  | @cons stage off site tail a b c first rest ready _ step _ ih =>
    cases two with
    | @cons _ _ _ _ _ y _ front last next _ step' more =>
      change Ready start l own a off at ready
      change Ready other l own t off at next
      change Site start l own stage site a first b at step
      change Site other l own stage site t front y at step'
      have same : a.pc = t.pc := by rw [ready.pc,next.pc,pc]
      have link := step.link.trans ((congrArg (fun p => p + BitVec.ofNat 64 (site + 4)) pc).trans step'.link.symm)
      rw [step.record,step'.record,prelude_public stage site same,
        step.call.public_trace step'.call pc link,ih more]

#print axioms sequence_of
#print axioms walk_public

end Crypto.BlsMillerDouble.RISCV64
