import Proofs.BlsKeyValidatePoint.X86Image
import Proofs.BlsG1Uncompress.X86CompleteFamily
import Proofs.BlsG1InSubgroup.X86Linked

set_option maxRecDepth 18000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule sumFamily)
open Crypto.BlsKeyValidatePoint.Image (x86UncompressDelta x86SubgroupDelta)

def parserBase (base : Val) : Val := base + BitVec.ofInt 64 x86UncompressDelta
def subgroupBase (base : Val) : Val := base + BitVec.ofInt 64 x86SubgroupDelta

def wrapperFamily (adx : Bool) (base : Val) : Family Unit :=
  { BlsG1Uncompress.X86_64.wrapperFamily base with
    bytes := fun _ => bytes adx
    decoder := fun _ => decodeChunk }

abbrev LinkedImage (adx : Bool) :=
  Unit ⊕ BlsG1Uncompress.X86_64.CompleteImage adx ⊕ BlsG1InSubgroup.X86_64.LinkedImage

def family (adx : Bool) (base : Val) : Family (LinkedImage adx) :=
  sumFamily (wrapperFamily adx base) <|
    sumFamily (BlsG1Uncompress.X86_64.completeFamily adx (parserBase base))
      (BlsG1InSubgroup.X86_64.linkedFamily adx (subgroupBase base))

theorem embed_wrapper {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (wrapperFamily adx base) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  path.sumLeft _

theorem embed_parser {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (BlsG1Uncompress.X86_64.completeFamily adx (parserBase base)) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  (path.sumLeft _).sumRight _

theorem embed_subgroup {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (BlsG1InSubgroup.X86_64.linkedFamily adx (subgroupBase base)) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  (path.sumRight _).sumRight _

def idle (scope : BorrowScope) : Environment scope where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idle_state (scope : BorrowScope) (tick : Nat) (s : Cpu) :
    ({s with mem := (idle scope).memory tick s} : Cpu) = s := by cases s; rfl

theorem idle_replay {Image : Type} {image : Family Image} {auth : Authority}
    {scope : BorrowScope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule image auth (idle scope) tick s events out) :
    LinkedReplay image auth s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed rights _ ih =>
    rw [idle_state] at fetched ih
    exact .step live fetched form observed rights ih

theorem weaken {Image : Type} {image : Family Image} {child parent : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay image child s events t)
    (read : ∀ p, child.readable p → parent.readable p)
    (write : ∀ p, child.writable p → parent.writable p)
    (exec : ∀ p, child.executable p → parent.executable p) :
    LinkedReplay image parent s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨fun p hit => ⟨(grants.1 p hit).1, exec p (grants.1 p hit).2⟩, ?_⟩ ih
    intro access member p hit
    obtain ⟨canonical, available⟩ := grants.2 access member p hit
    refine ⟨canonical, ?_⟩
    cases kind : access.write
    · exact read p (by simpa only [kind, Bool.false_eq_true, if_false] using available)
    · exact write p (by simpa only [kind, if_true] using available)

end Crypto.BlsKeyValidatePoint.X86_64
