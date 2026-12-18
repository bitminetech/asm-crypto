import Proofs.BlsSimpleSwu.X86Scope

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.X86_64 (Environment)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

inductive Scheduled (fast : Bool) (base : Val) (ra : Authority) {sc : BorrowScope} (env : Environment sc) :
    Nat → Cpu → List Event → Cpu → Prop where
  | linked {ι : Type} {f : Family ι} {tick : Nat} {s t : Cpu} {ev : List Event}
      (part : Piece fast base f) (path : LinkedSchedule f ra env tick s ev t) :
      Scheduled fast base ra env tick s ev t
  | curve {r : Authority} {tick : Nat} {s t : Cpu} {ev : List Event}
      (start : Cpu) (pc : start.rip = CallSite.curveOne.target fast base) (rights : Subset r ra)
      (path : @BlsSwuG.X86_64.ScheduledPath ⟨fast⟩ start r sc env tick s ev t) :
      Scheduled fast base ra env tick s ev t
  | append {tick : Nat} {s t u : Cpu} {e f : List Event}
      (before : Scheduled fast base ra env tick s e t) (after : Scheduled fast base ra env (tick + e.length) t f u) :
      Scheduled fast base ra env tick s (e ++ f) u

theorem Path.scheduled (path : Path fast base ra s ev t)
    (env : Environment (scope fast base a)) (perm : ScopedAuthority (scope fast base a) ra)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed (scope fast base a) s.mem.read m.read) :
    ∃ out, Scheduled fast base ra env tick {s with mem := m} ev {t with mem := out} ∧
      KeepsBorrowed (scope fast base a) t.mem.read out.read := by
  letI : BlsSwuG.X86_64.FeatureProfile := ⟨fast⟩
  induction path generalizing tick m with
  | linked part run =>
    obtain ⟨out,way,held⟩ := run.scheduled env perm
      (fun i j hj => .inl (.inl (.inl ⟨_,_,part,i,j,hj,rfl⟩))) tick m same
    exact ⟨out,.linked part way,held⟩
  | @curve r start last events pc sub run =>
    have image : BlsSwuG.X86_64.ImageBorrow start (scope fast base a) :=
      ⟨fun i j hj => .inl (.inl (.inr (.inl ⟨start,pc,i,j,hj,rfl⟩)))⟩
    obtain ⟨out,way,held⟩ := run.scheduled env (scoped_subset perm sub) image tick m same
    exact ⟨out,.curve start pc sub way,held⟩
  | @append start mid last e f _ _ h k =>
    obtain ⟨mem,way,held⟩ := h tick m same
    obtain ⟨out,after,kept⟩ := k (tick + e.length) mem held
    exact ⟨out,.append way after,kept⟩

#print axioms Path.scheduled

end Crypto.BlsSimpleSwu.X86_64
