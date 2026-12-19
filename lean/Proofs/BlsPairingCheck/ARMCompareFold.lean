import Proofs.BlsPairingCheck.ARMCompareTrace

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
structure ComparedPrefix (src : Word) (l : Layout) (i n k j : Nat) (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.pc = s.pc + BitVec.ofNat 64 (24*j)
  reading : Comparing l src (2*j) t


theorem ComparedPrefix.ready (_h : Cursor start l 560 i n k s)
    (allowed : CheckSpan s l.temp src)
    (v : ComparedPrefix src l i n k j s t) (fit : 2*j + 2 ≤ 6) : CheckReady t :=
  v.reading.ready (allowed.keep v.same) fit

theorem Cursor.compare_words (h : Cursor start l 560 i n k s)
    (c : Comparing l src 0 s) (allowed : CheckSpan s l.temp src)
    (j : Nat) (fit : 2*j ≤ 6) : ComparedPrefix src l i n k j s (runDecoded (checks j) s) := by
  induction j with
  | zero =>
    exact ⟨.refl _,rfl,h.ptrs,by simp [checks,runDecoded],c⟩
  | succ j ih =>
    have prev := ih (by omega)
    have ok := ComparedPrefix.ready h allowed prev (by omega)
    have e := ok.effect prev.ptrs
    rw [checks_next,run_append]
    refine ⟨prev.fixed.trans e.fixed,e.same.trans prev.same,e.ptrs,?_,?_⟩
    · rw [e.pc,prev.pc,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
    · rw [Nat.mul_succ]
      exact prev.reading.next e

theorem Cursor.compare_events (h : Related start other) (a : Cursor start l 560 i n k s) (b : Cursor other l 560 i n k t)
    (p : Comparing l src 0 s) (d : Comparing l src 0 t) (allowed : CheckSpan s l.temp src) (allowed2 : CheckSpan t l.temp src)
    (j : Nat) (fit : 2*j ≤ 6) :
    decodedEvents (checks j) s = decodedEvents (checks j) t ∧ (decodedEvents (checks j) s).length ≤ 8*j := by
  induction j with
  | zero => exact ⟨rfl,by simp [checks,decodedEvents]⟩
  | succ j ih =>
    obtain ⟨events,lim⟩ := ih (by omega)
    have x := a.compare_words p allowed j (by omega)
    have y := b.compare_words d allowed2 j (by omega)
    have v := ComparedPrefix.ready a allowed x (by omega)
    have w := ComparedPrefix.ready b allowed2 y (by omega)
    have eq := Cursor.common h a b
    have next := cmp_public v w (by rw [x.pc,y.pc,eq.1]) (by rw [x.fixed.stack,y.fixed.stack,eq.2])
      (x.reading.left.trans y.reading.left.symm) (x.reading.right.trans y.reading.right.symm)
    unfold cmpEvents at next
    rw [checks_next,decodedEvents_append,decodedEvents_append]
    refine ⟨congrArg₂ List.append events next,?_⟩
    rw [List.length_append]
    have step := cmp_limit (runDecoded (checks j) s)
    unfold cmpEvents at step
    omega

#print axioms ComparedPrefix.ready
#print axioms Cursor.compare_words
#print axioms Cursor.compare_events

end Crypto.BlsPairingCheck.ARM64
