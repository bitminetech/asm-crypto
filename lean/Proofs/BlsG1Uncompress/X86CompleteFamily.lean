import Proofs.BlsG1Uncompress.X86SqrtReplay
import Proofs.BlsG1Uncompress.X86SignChild
import Proofs.BlsG1Uncompress.X86NegateWrapper
import Proofs.BlsG1Uncompress.X86Add

set_option maxRecDepth 30000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule sumFamily)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def signParts (fast : Bool) : Type :=
  if fast then Crypto.BlsFpSignBit.X86_64.ADX.Image else Crypto.BlsFpSignBit.X86_64.StandardCall.Image

def signFamily (fast : Bool) (base : Val) : Family (signParts fast) :=
  match fast with
  | false => Crypto.BlsFpSignBit.X86_64.StandardCall.family (afterCubeTarget base .sign)
  | true => Crypto.BlsFpSignBit.X86_64.ADX.family (afterCubeTarget base .sign)

abbrev CompleteImage (fast : Bool) := (Unit ⊕ Unit ⊕ sqrtParserPart fast) ⊕ Unit ⊕ signParts fast ⊕ Unit

def completeFamily (fast : Bool) (base : Val) : Family (CompleteImage fast) :=
  sumFamily (sqrtFamily fast base) (sumFamily (addFamily base) (sumFamily (signFamily fast base) (negateFamily fast base)))

theorem wrapper_in_parser {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (profileWrapperFamily fast base) rights s events t) :
    LinkedReplay (sqrtParserFamily fast base) rights s events t := by
  cases fast with
  | false => exact wrapper_standard_parser_family path
  | true => exact wrapper_adx_parser_family path

theorem wrapper_in_complete {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (profileWrapperFamily fast base) rights s events t) :
    LinkedReplay (completeFamily fast base) rights s events t :=
  (((wrapper_in_parser path).sumRight _).sumRight _).sumLeft _

theorem linked_schedule_weaken {Image : Type} {family : Family Image} {child parent : Authority}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat}
    {s t : Cpu} {events : List Event} (path : LinkedSchedule family child env tick s events t)
    (read : ∀ p, child.readable p → parent.readable p)
    (write : ∀ p, child.writable p → parent.writable p)
    (exec : ∀ p, child.executable p → parent.executable p) :
    LinkedSchedule family parent env tick s events t := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form seen grants _ ih =>
    refine .step live fetched form seen ⟨fun p hit => ⟨(grants.1 p hit).1, exec p (grants.1 p hit).2⟩, ?_⟩ ih
    intro access member p hit
    obtain ⟨canonical, available⟩ := grants.2 access member p hit
    refine ⟨canonical, ?_⟩
    cases kind : access.write
    · exact read p (by simpa only [kind, Bool.false_eq_true, if_false] using available)
    · exact write p (by simpa only [kind, if_true] using available)

theorem schedule_on_caller {Image : Type} {family : Family Image} {outer : Authority}
    {scope : BorrowScope} {code : Val → Prop} {s t : Cpu} {events : List Event}
    (path : LinkedReplay family (parserAuthority outer scope code) s events t)
    (env : Environment scope) (codeProtected : ∀ p, code p → scope.protected p)
    (images : ∀ image : Image, ∀ offset < byteLength (family.bytes image),
      scope.protected (family.address image + BitVec.ofNat 64 offset)) :
    ∃ out, LinkedSchedule family outer env 0 s events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read ∧
      ∀ e ∈ events, CallAccess scope (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2) := by
  have insideScope := parser_authority_scoped outer scope code codeProtected
  obtain ⟨out, walk, kept⟩ := path.scheduled env insideScope images 0 s.mem (KeepsBorrowed.refl _ _)
  have start : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [start] at walk
  exact ⟨out, linked_schedule_weaken walk (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1),
    kept, path.borrowed_accesses insideScope⟩

end Crypto.BlsG1Uncompress.X86_64
