import Proofs.BlsMillerLoop.X86Embed
import Proofs.BlsFp12Square.X86Schedule
import Proofs.BlsFp12MulLineStandard.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

variable [FeatureProfile]

structure ImageBorrow (start : Cpu) (scope : BorrowScope) : Prop where
  code : ∀ (i : Piece) (j : Nat), j < byteLength (i.bytes start) →
    scope.protected (i.addr start + BitVec.ofNat 64 j)

theorem ImageBorrow.point {start t : Cpu} {scope : BorrowScope} {add : Bool}
    (h : ImageBorrow start scope) (pc : t.rip = stepBase add start.rip) :
    BlsMiller.X86_64.ImageBorrow add t scope := by
  constructor
  intro i j fit
  rw [point_address pc]
  rw [point_bytes start t i] at fit
  exact h.code (.point add i) j fit

theorem ImageBorrow.square {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = squareBase start.rip) :
    BlsFp12Square.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [square_address pc]
  exact h.code (.square i) j fit

theorem ImageBorrow.line {start t : Cpu} {scope : BorrowScope}
    (h : ImageBorrow start scope) (pc : t.rip = lineBase start.rip) :
    BlsFp12MulLineStandard.X86_64.ImageBorrow t scope := by
  constructor
  intro i j fit
  rw [line_address pc]
  exact h.code (.line i) j fit

inductive Path (start : Cpu) (a : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | wrapper {s t : Cpu} {es : List Event}
      (path : LinkedReplay (X86_64.wrapper start.rip) a s es t) :
      Path start a s es t
  | point {add : Bool} {child s t : Cpu} {es : List Event}
      (pc : child.rip = stepBase add start.rip)
      (path : BlsMiller.X86_64.Path add child a s es t) :
      Path start a s es t
  | square {child s t : Cpu} {es : List Event}
      (pc : child.rip = squareBase start.rip)
      (path : BlsFp12Square.X86_64.Path child a s es t) :
      Path start a s es t
  | line {child s t : Cpu} {es : List Event}
      (pc : child.rip = lineBase start.rip)
      (path : BlsFp12MulLineStandard.X86_64.Path child a s es t) :
      Path start a s es t
  | append {s mid t : Cpu} {xs ys : List Event}
      (front : Path start a s xs mid)
      (back : Path start a mid ys t) :
      Path start a s (xs ++ ys) t

inductive ScheduledPath (start : Cpu) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath start a env tick s [] s
  | wrapper {tick : Nat} {s t : Cpu} {es : List Event}
      (path : LinkedSchedule (X86_64.wrapper start.rip) a env tick s es t) :
      ScheduledPath start a env tick s es t
  | point {tick : Nat} {add : Bool} {child s t : Cpu} {es : List Event}
      (pc : child.rip = stepBase add start.rip)
      (path : BlsMiller.X86_64.ScheduledPath add child a env tick s es t) :
      ScheduledPath start a env tick s es t
  | square {tick : Nat} {child s t : Cpu} {es : List Event}
      (pc : child.rip = squareBase start.rip)
      (path : BlsFp12Square.X86_64.ScheduledPath child a env tick s es t) :
      ScheduledPath start a env tick s es t
  | line {tick : Nat} {child s t : Cpu} {es : List Event}
      (pc : child.rip = lineBase start.rip)
      (path : BlsFp12MulLineStandard.X86_64.ScheduledPath child a env tick s es t) :
      ScheduledPath start a env tick s es t
  | append {tick : Nat} {s mid t : Cpu} {xs ys : List Event}
      (front : ScheduledPath start a env tick s xs mid)
      (back : ScheduledPath start a env (tick + xs.length) mid ys t) :
      ScheduledPath start a env tick s (xs ++ ys) t

variable {start s t : Cpu} {a : Authority} {es : List Event} {scope : BorrowScope}

theorem Path.rights (p : Path start a s es t) (rights : ScopedAuthority scope a) :
    ∀ e ∈ es, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction p with
  | nil => simp
  | wrapper path => exact path.borrowed_accesses rights
  | point _ path | square _ path | line _ path => exact path.rights rights
  | append _ _ first second =>
    intro e hit
    exact (List.mem_append.mp hit).elim (first e) (second e)

theorem Path.platform (p : Path start a s es t) : platformState t = platformState s := by
  induction p with
  | nil => rfl
  | wrapper path => exact path.keeps_platform
  | point _ path | square _ path | line _ path => exact path.platform
  | append _ _ first second => exact second.trans first

theorem Path.scheduled (p : Path start a s es t) (env : Environment scope)
    (rights : ScopedAuthority scope a) (held : ImageBorrow start scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ n, ScheduledPath start a env tick {s with mem := m} es {t with mem := n} ∧
      KeepsBorrowed scope t.mem.read n.read := by
  induction p generalizing tick m with
  | nil => exact ⟨m,.nil _ _,same⟩
  | wrapper path =>
    obtain ⟨n,h,r⟩ := path.scheduled env rights (fun _ => held.code .wrapper) tick m same
    exact ⟨n,.wrapper h,r⟩
  | point pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env rights (held.point pc) tick m same
    exact ⟨n,.point pc h,r⟩
  | square pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env rights (held.square pc) tick m same
    exact ⟨n,.square pc h,r⟩
  | line pc path =>
    obtain ⟨n,h,r⟩ := path.scheduled env rights (held.line pc) tick m same
    exact ⟨n,.line pc h,r⟩
  | @append _ _ _ xs _ _ _ first second =>
    obtain ⟨mid,h,r⟩ := first tick m same
    obtain ⟨n,u,v⟩ := second (tick + xs.length) mid r
    exact ⟨n,.append h u,v⟩

#print axioms ImageBorrow.point
#print axioms ImageBorrow.square
#print axioms ImageBorrow.line
#print axioms Path.rights
#print axioms Path.platform
#print axioms Path.scheduled

end Crypto.BlsMillerLoop.X86_64
