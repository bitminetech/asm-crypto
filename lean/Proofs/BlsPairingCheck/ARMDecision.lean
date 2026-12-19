import Proofs.BlsPairingCheck.ARMEnqueue
import Proofs.BlsPairingCheck.ARMFilled
import Proofs.BlsPairingCheck.ARMConsume
import Proofs.BlsPairingCheck.ARMGuards

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {off j m d endAt bound zBound : Nat} {z w : Arm64.State} {fs : Trace}

def Reaches (start : Arm64.State) (other : Arm64.State)
    (l : Layout) (s t : Arm64.State) (j m d endAt bound : Nat) : Prop :=
  ∃ u z es, es.length ≤ bound ∧ Across start l j m d endAt s es u ∧
    Across other l j m d endAt t es z

theorem Across.then_do (a : Across start l i n k off s es t)
    (b : Across start l j m d endAt t fs u) :
    Across start l j m d endAt s (es ++ fs) u :=
  ⟨a.toMotion.append b.toMotion,b.same.trans a.same,b.cursor⟩

theorem Reaches.extend (a : Reaches start other l s t i n k off bound)
    (f : ∀ u z : Arm64.State, Cursor start l off i n k u → Cursor other l off i n k z →
      Reaches start other l u z j m d endAt zBound) :
    Reaches start other l s t j m d endAt (bound + zBound) := by
  obtain ⟨u,z,es,lim,one,two⟩ := a
  obtain ⟨w,y,fs,fin,p,q⟩ := f u z one.cursor two.cursor
  exact ⟨_,_,_,by rw [List.length_append];exact Nat.add_le_add lim fin,one.then_do p,two.then_do q⟩

theorem Reaches.weaken (a : Reaches start other l s t i n k off bound)
    (w : bound ≤ zBound) : Reaches start other l s t i n k off zBound := by
  obtain ⟨u,z,es,lim,one,two⟩ := a
  exact ⟨u,z,es,lim.trans w,one,two⟩

def drainAt (k : Nat) := if k = 0 then 516 else 432
def followAt (n k : Nat) := if n = 0 ∨ k = 4 then drainAt k else 228
def scanAt (n : Nat) := if n = 0 then 516 else 228

theorem Cursor.enqueue_pair (h : Related start other) (a : Cursor start l 404 i n k s) (b : Cursor other l 404 i n k t) :
    Reaches start other l s t i n (k+1) 408 3 :=
  Cursor.pair_route (r := .enqueue) h a b (a.enqueue_effect) (b.enqueue_effect)

theorem Cursor.consume_pair (h : Related start other) (a : Cursor start l 408 i (n+1) k s) (b : Cursor other l 408 i (n+1) k t) (fit : n < 2^64) :
    Reaches start other l s t (i+1) n k (if n = 0 then 428 else 420) 3 :=
  Cursor.pair_route (r := .consume) h a b (a.consume_effect fit) (b.consume_effect fit)

theorem Cursor.filled_pair (h : Related start other) (a : Cursor start l 420 i n k s) (b : Cursor other l 420 i n k t) (fit : k < 2^64) :
    Reaches start other l s t i n k (if k = 4 then 428 else 228) 3 :=
  Cursor.pair_route (r := .filled) h a b (a.filled_effect fit) (b.filled_effect fit)

theorem Cursor.drain_pair (h : Related start other) (a : Cursor start l 428 i n k s) (b : Cursor other l 428 i n k t) (fit : k < 2^64) :
    Reaches start other l s t i n k (if k = 0 then 516 else 432) 3 :=
  Cursor.pair_route (r := .drain) h a b (a.drain_effect fit) (b.drain_effect fit)

theorem Cursor.restart_pair (h : Related start other) (a : Cursor start l 508 i n k s) (b : Cursor other l 508 i n k t) (fit : n < 2^64) :
    Reaches start other l s t i n 0 (if n = 0 then 516 else 228) 3 :=
  Cursor.pair_route (r := .restart) h a b (a.restart_effect fit) (b.restart_effect fit)

theorem Cursor.initial_pair (h : Related start other) (a : Cursor start l 224 i n k s) (b : Cursor other l 224 i n k t) (fit : n < 2^64) :
    Reaches start other l s t i n k (if n = 0 then 516 else 228) 3 :=
  Cursor.pair_route (r := .initial) h a b (a.initial_effect fit) (b.initial_effect fit)

theorem Cursor.begin_scan (h : Related start other) (a : Cursor start l 224 i n k s) (b : Cursor other l 224 i n k t)
    (hn : n < 2^64) : Reaches start other l s t i n k (scanAt n) 6 := by
  exact (Cursor.initial_pair h a b hn).weaken (by decide)

theorem Cursor.resume_scan (h : Related start other) (a : Cursor start l 408 i (n+1) k s) (b : Cursor other l 408 i (n+1) k t)
    (hn : n < 2^64) (hk : k ≤ 4) :
    Reaches start other l s t (i+1) n k (followAt n k) 9 := by
  have p := Cursor.consume_pair h a b hn
  have fit : k < 2^64 := by omega
  by_cases last : n = 0
  · rw [if_pos last] at p
    rw [followAt,if_pos (.inl last)]
    have g : Reaches start other l s t (i+1) n k (drainAt k) 6 := by
      exact p.extend (fun _ _ x y => Cursor.drain_pair h x y fit)
    exact g.weaken (by decide)
  · simp only [last,if_false,followAt,false_or] at p ⊢
    have g : Reaches start other l s t (i+1) n k (if k = 4 then 428 else 228) 6 :=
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
#print axioms Cursor.initial_pair
#print axioms Cursor.begin_scan
#print axioms Cursor.resume_scan

end Crypto.BlsPairingCheck.ARM64
