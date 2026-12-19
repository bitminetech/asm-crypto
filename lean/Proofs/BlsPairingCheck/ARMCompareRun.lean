import Proofs.BlsPairingCheck.ARMCompareFold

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

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

variable {b : Word}
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
variable {src : Word}

theorem Cursor.check_all (h : Cursor start l 560 i n k s)
    (c : Comparing l src 0 s) (allowed : CheckSpan s l.temp src) :
    let t := runDecoded (checks 3) s
    Across start l i n k 632 s (decodedEvents (checks 3) s) t ∧ Comparing l src 6 t := by
  have eff := h.compare_words c allowed 3 (by decide)
  have run : Path start.pc s (decodedEvents (checks 3) s) (runDecoded (checks 3) s) :=
    fragment_exact (h.active.placed .wrapper) comparison_checked.2.1 h.pc (eff.fixed.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded (checks 3) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start l s (decodedEvents (checks 3) s) (runDecoded (checks 3) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨⟨step,eff.same,h.advance step ?_ eff.ptrs⟩,eff.reading⟩
  rw [eff.pc,h.pc,BitVec.add_assoc]
  rfl

theorem Cursor.check_pair (h : Related start other) (a : Cursor start l 560 i n k s) (b : Cursor other l 560 i n k t)
    (p : Comparing l src 0 s) (d : Comparing l src 0 t)
    (ls : CheckSpan s l.temp src) (rs : CheckSpan t l.temp src) :
    ∃ u z es, es.length ≤ 48 ∧
      Across start l i n k 632 s es u ∧ Across other l i n k 632 t es z ∧
      Comparing l src 6 u ∧ Comparing l src 6 z := by
  obtain ⟨same,bound⟩ := Cursor.compare_events h a b p d ls rs 3 (by decide)
  obtain ⟨x,y⟩ := a.check_all p ls
  obtain ⟨u,v⟩ := b.check_all d rs
  rw [← same] at u
  exact ⟨_,_,_,bound.trans (by decide),x,u,y,v⟩

theorem Cursor.differences (h : Related start other) (a : Cursor start l 540 i n k s) (b : Cursor other l 540 i n k t)
    (ls : OneData start l) (rs : OneData other l) :
    ∃ u z es, es.length ≤ 55 ∧
      Across start l i n k 632 s es u ∧ Across other l i n k 632 t es z ∧
      Comparing l (oneBase start.pc) 6 u ∧ Comparing l (oneBase other.pc) 6 z := by
  obtain ⟨x,p⟩ := a.start_check
  obtain ⟨y,d⟩ := b.start_check
  have pos := Cursor.common h a b
  have same := check_public pos.1 pos.2
  rw [← same] at y
  have sa := x.cursor.check_span ls
  have sb := y.cursor.check_span rs
  rw [← h.pc] at d sb
  obtain ⟨u,z,back,bound,g,w,r,m⟩ := Cursor.check_pair h x.cursor y.cursor p d sa sb
  rw [h.pc] at m
  exact ⟨_,_,_,by rw [List.length_append];exact Nat.add_le_add (check_limit s) bound,
    x.then_do g,y.then_do w,r,m⟩

#print axioms Cursor.check_all
#print axioms Cursor.check_pair
#print axioms Cursor.differences

end Crypto.BlsPairingCheck.ARM64
