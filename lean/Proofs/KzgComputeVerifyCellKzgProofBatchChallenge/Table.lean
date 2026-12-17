import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashCall

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

def headerWord (b : Buffers) (q : Request) (i : Nat) : Address :=
  if h : i < 7 then (b.layout q.m q.n).header[i] else 0

def install (b : Buffers) (q : Request) (m : Memory) :=
  writeWords m b.request.base (b.headerWord q) 7

def slot (b : Buffers) (count i : Nat) := regionSlice (b.table count) (8 * i) 8

def insert (b : Buffers) (count i : Nat) (m : Memory) :=
  m.write64 (b.slot count i).base (b.commitments.item 48 i).base

structure Built (b : Buffers) (q : Request) (m : Memory) (k : Nat) : Prop where
  header : ∀ i : Fin 7, m.read64 (b.request.base + BitVec.ofNat 64 (8 * i.val)) =
    (b.layout q.m q.n).header[i.val]
  entries : ∀ i : Fin q.m, i.val < k →
    m.read64 (b.slot q.m i.val).base = (b.commitments.item 48 i.val).base

variable {b : Buffers} {q : Request} {m n : Memory} {k : Nat}

theorem installed (b : Buffers) (q : Request) (m : Memory) : b.Built q (b.install q m) 0 := by
  constructor
  · intro i
    rw [install,writeWords_word _ _ _ _ _ i.isLt (by decide),headerWord,dif_pos i.isLt]
  · intro i bad
    exact False.elim (Nat.not_lt_zero i.val bad)

theorem Ready.install_kept (v : b.Ready q) (m : Memory) {r : Region}
    (disjoint : b.request.Disjoint r) : Same m (b.install q m) r := by
  intro x hit
  have good := (v.inside b.request (by simp)).1
  exact writeWords_outside m b.request.base _ 7 x
    (caller_outside_delta _ good _ fun bad => disjoint x ⟨bad,hit⟩)

theorem Ready.slot (v : b.Ready q) (i : Fin q.m) :
    (b.slot q.m i.val).Valid ∧
    (∀ p, (b.slot q.m i.val).Contains p → (b.table q.m).Contains p) := by
  have table := (v.inside (b.table q.m) (by simp)).1
  have fit : 8 * i.val + 8 ≤ (b.table q.m).bytes := by change _ ≤ 8 * q.m; omega
  exact ⟨regionSlice_valid _ _ _ table fit,regionSlice_inside _ _ _ table fit⟩

theorem Ready.request_apart (v : b.Ready q) : b.request.Disjoint (b.table q.m) := by
  have fit := workspace_fits q _ v.capacity
  exact regionSlices_disjoint _ _ _ _ _ v.scratch (by decide) (by omega)

theorem Built.move (a : b.Built q m k) (v : b.Ready q)
    (head : Same m n b.request) (table : Same m n (b.table q.m)) : b.Built q n k := by
  constructor
  · intro i
    exact (head.word (v.inside _ (by simp)).1 (8 * i.val) (by change _ ≤ 56;omega)).trans (a.header i)
  · intro i hi
    exact (table.word (v.inside _ (by simp)).1 (8 * i.val) (by change _ ≤ 8 * q.m;omega)).trans
      (a.entries i hi)

theorem Built.extend (a : b.Built q m k) (v : b.Ready q) (lt : k < q.m) :
    b.Built q (b.insert q.m k m) (k+1) := by
  obtain ⟨valid,inside⟩ := v.slot ⟨k,lt⟩
  have keep : Same m (b.insert q.m k m) b.request :=
    write_away m _ _ valid (fun p hit => v.request_apart p ⟨hit.2,inside p hit.1⟩)
  constructor
  · intro i
    exact (keep.word (v.inside _ (by simp)).1 (8 * i.val) (by change _ ≤ 56;omega)).trans (a.header i)
  · intro i hi
    by_cases eq : i.val = k
    · rw [eq,insert,stored]
    have before : i.val < k := by omega
    have apart : (b.slot q.m i.val).Disjoint (b.slot q.m k) :=
      regionSlices_disjoint _ _ _ _ _ (v.inside _ (by simp)).1
        (by omega) (by change _ ≤ 8 * q.m; omega)
    have kept : Same m (b.insert q.m k m) (b.slot q.m i.val) :=
      write_away m _ _ valid (fun p hit => apart p hit.symm)
    exact (kept.first (v.slot i).1 (Nat.le_refl _)).trans (a.entries i before)

theorem Built.complete (a : b.Built q m q.m) : b.Prepared q m :=
  ⟨a.header,fun i => a.entries i i.isLt⟩

#print axioms installed
#print axioms Built.extend
#print axioms Built.complete
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
