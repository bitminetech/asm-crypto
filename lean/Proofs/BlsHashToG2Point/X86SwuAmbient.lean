import Proofs.BlsSimpleSwu.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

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
variable {ev : List Event} {sc : BorrowScope}

open Crypto.BlsSimpleSwu.X86_64

theorem swu_ambient (path : Path fast base ra s ev t)
    (code : ∀ p, images fast base p → sc.protected p)
    (env : Environment sc) (perm : ScopedAuthority sc ra)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed sc s.mem.read m.read) :
    ∃ out, Scheduled fast base ra env tick {s with mem := m} ev {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read := by
  letI : BlsSwuG.X86_64.FeatureProfile := ⟨fast⟩
  induction path generalizing tick m with
  | linked part run =>
    obtain ⟨out,way,held⟩ := run.scheduled env perm
      (fun i j hj => code _ (.inl ⟨_,_,part,i,j,hj,rfl⟩)) tick m same
    exact ⟨out,.linked part way,held⟩
  | @curve r start last events pc sub run =>
    have image : BlsSwuG.X86_64.ImageBorrow start sc :=
      ⟨fun i j hj => code _ (.inr (.inl ⟨start,pc,i,j,hj,rfl⟩))⟩
    obtain ⟨out,way,held⟩ := run.scheduled env (scoped_subset perm sub) image tick m same
    exact ⟨out,.curve start pc sub way,held⟩
  | @append start mid last e f _ _ h k =>
    obtain ⟨mem,way,held⟩ := h tick m same
    obtain ⟨out,after,kept⟩ := k (tick + e.length) mem held
    exact ⟨out,.append way after,kept⟩

#print axioms swu_ambient

end Crypto.BlsHashToG2Point.X86_64.Stages
