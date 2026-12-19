import Proofs.BlsPairingCheck.RISCVEnqueue
import Proofs.BlsPairingCheck.RISCVFilled
import Proofs.BlsPairingCheck.RISCVConsume
import Proofs.BlsPairingCheck.RISCVGuards

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {off j m d endAt bound zBound : Nat} {z w : Crypto.RISCV64.CPU} {fs : Trace}

def Reaches (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (other : Crypto.RISCV64.CPU) (rc : BorrowScope)
    (l : Layout) (s t : Crypto.RISCV64.CPU) (j m d endAt bound : Nat) : Prop :=
  ∃ u z es, es.length ≤ bound ∧ Across start sc l j m d endAt s es u ∧
    Across other rc l j m d endAt t es z

theorem Across.then_do (a : Across start sc l i n k off s es t)
    (b : Across start sc l j m d endAt t fs u) :
    Across start sc l j m d endAt s (es ++ fs) u :=
  ⟨a.toMotion.append b.toMotion,b.same.trans a.same,b.cursor⟩

theorem Reaches.extend (a : Reaches start sc other rc l s t i n k off bound)
    (f : ∀ u z : Crypto.RISCV64.CPU, Cursor start sc l off i n k u → Cursor other rc l off i n k z →
      Reaches start sc other rc l u z j m d endAt zBound) :
    Reaches start sc other rc l s t j m d endAt (bound + zBound) := by
  obtain ⟨u,z,es,lim,one,two⟩ := a
  obtain ⟨w,y,fs,fin,p,q⟩ := f u z one.cursor two.cursor
  exact ⟨_,_,_,by rw [List.length_append];exact Nat.add_le_add lim fin,one.then_do p,two.then_do q⟩

theorem Reaches.weaken (a : Reaches start sc other rc l s t i n k off bound)
    (w : bound ≤ zBound) : Reaches start sc other rc l s t i n k off zBound := by
  obtain ⟨u,z,es,lim,one,two⟩ := a
  exact ⟨u,z,es,lim.trans w,one,two⟩

def drainAt (k : Nat) := if k = 0 then 298 else 216
def followAt (n k : Nat) := if n = 0 ∨ k = 4 then drainAt k else 104
def scanAt (n : Nat) := if n = 0 then 298 else 104

theorem Cursor.enqueue_pair (h : Related start other) (a : Cursor start sc l 194 i n k s) (b : Cursor other rc l 194 i n k t) :
    Reaches start sc other rc l s t i n (k+1) 196 3 :=
  Cursor.pair_route (r := .enqueue) h a b (a.enqueue_effect) (b.enqueue_effect)

theorem Cursor.consume_pair (h : Related start other) (a : Cursor start sc l 196 i (n+1) k s) (b : Cursor other rc l 196 i (n+1) k t) (fit : n < 2^64) :
    Reaches start sc other rc l s t (i+1) n k (if n = 0 then 212 else 206) 3 :=
  Cursor.pair_route (r := .consume) h a b (a.consume_effect fit) (b.consume_effect fit)

theorem Cursor.filled_pair (h : Related start other) (a : Cursor start sc l 206 i n k s) (b : Cursor other rc l 206 i n k t) (fit : k < 2^64) :
    Reaches start sc other rc l s t i n k (if k = 4 then 212 else 104) 3 :=
  Cursor.pair_route (r := .filled) h a b (a.filled_effect fit) (b.filled_effect fit)

theorem Cursor.drain_pair (h : Related start other) (a : Cursor start sc l 212 i n k s) (b : Cursor other rc l 212 i n k t) (fit : k < 2^64) :
    Reaches start sc other rc l s t i n k (if k = 0 then 298 else 216) 3 :=
  Cursor.pair_route (r := .drain) h a b (a.drain_effect fit) (b.drain_effect fit)

theorem Cursor.restart_pair (h : Related start other) (a : Cursor start sc l 292 i n k s) (b : Cursor other rc l 292 i n k t) (fit : n < 2^64) :
    Reaches start sc other rc l s t i n 0 (if n = 0 then 298 else 104) 3 :=
  Cursor.pair_route (r := .restart) h a b (a.restart_effect fit) (b.restart_effect fit)

theorem Cursor.initial_rv_pair (h : Related start other) (a : Cursor start sc l 98 i n k s) (b : Cursor other rc l 98 i n k t) (fit : n < 2^64) :
    Reaches start sc other rc l s t i n k (if n = 0 then 102 else 104) 3 :=
  Cursor.pair_route (r := .initial) h a b (a.initial_effect fit) (b.initial_effect fit)

theorem Cursor.vacant_pair (h : Related start other) (a : Cursor start sc l 102 i n k s) (b : Cursor other rc l 102 i n k t) :
    Reaches start sc other rc l s t i n k 298 3 :=
  Cursor.pair_route (r := .vacant) h a b (a.vacant_effect) (b.vacant_effect)

theorem Cursor.begin_scan (h : Related start other) (a : Cursor start sc l 98 i n k s) (b : Cursor other rc l 98 i n k t)
    (hn : n < 2^64) : Reaches start sc other rc l s t i n k (scanAt n) 6 := by
  have e := Cursor.initial_rv_pair h a b hn
  by_cases empty : n = 0
  · simp only [empty,if_true,scanAt] at e ⊢
    exact e.extend (fun _ _ x y => Cursor.vacant_pair h x y)
  · simp only [empty,if_false,scanAt] at e ⊢
    exact e.weaken (by decide)

theorem Cursor.resume_scan (h : Related start other) (a : Cursor start sc l 196 i (n+1) k s) (b : Cursor other rc l 196 i (n+1) k t)
    (hn : n < 2^64) (hk : k ≤ 4) :
    Reaches start sc other rc l s t (i+1) n k (followAt n k) 9 := by
  have p := Cursor.consume_pair h a b hn
  have fit : k < 2^64 := by omega
  by_cases last : n = 0
  · rw [if_pos last] at p
    rw [followAt,if_pos (.inl last)]
    have g : Reaches start sc other rc l s t (i+1) n k (drainAt k) 6 := by
      exact p.extend (fun _ _ x y => Cursor.drain_pair h x y fit)
    exact g.weaken (by decide)
  · simp only [last,if_false,followAt,false_or] at p ⊢
    have g : Reaches start sc other rc l s t (i+1) n k (if k = 4 then 212 else 104) 6 :=
      p.extend (fun _ _ x y => Cursor.filled_pair h x y fit)
    by_cases large : k = 4
    · rw [if_pos large] at g ⊢
      exact g.extend (fun _ _ x y => Cursor.drain_pair h x y fit)
    · rw [if_neg large] at g ⊢
      exact g.weaken (by decide)

#print axioms Across.then_do
#print axioms Reaches.extend
#print axioms Reaches.weaken
#print axioms Cursor.enqueue_pair
#print axioms Cursor.consume_pair
#print axioms Cursor.filled_pair
#print axioms Cursor.drain_pair
#print axioms Cursor.restart_pair
#print axioms Cursor.initial_rv_pair
#print axioms Cursor.vacant_pair
#print axioms Cursor.begin_scan
#print axioms Cursor.resume_scan

end Crypto.BlsPairingCheck.RISCV64
