import Proofs.BlsPairingCheck.ARMProbeStep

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
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

structure Folded (q : Probe) (l : Layout) (i n k j : Nat) (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.pc = s.pc + BitVec.ofNat 64 (12*j)
  reading : Reading q l i (2*j) t


theorem Folded.ready (h : Cursor start l (readAt q) i n k s)
    (allowed : q.allowed l i)
    (v : Folded q l i n k j s t) (fit : 2*j + 2 ≤ q.words) : TestReady t :=
  v.reading.ready ((h.active.readable allowed).keep v.same) fit

theorem Cursor.fold_words (h : Cursor start l (readAt q) i n k s)
    (c : Reading q l i 0 s) (allowed : q.allowed l i)
    (j : Nat) (fit : 2*j ≤ q.words) : Folded q l i n k j s (runDecoded (probeWords j) s) := by
  induction j with
  | zero =>
    exact ⟨.refl _,rfl,h.ptrs,by simp [probeWords,runDecoded],c⟩
  | succ j ih =>
    have prev := ih (by omega)
    have ok := Folded.ready h allowed prev (by omega)
    have e := ok.effect prev.ptrs
    rw [probe_succ,run_append]
    refine ⟨prev.fixed.trans e.fixed,e.same.trans prev.same,e.ptrs,?_,?_⟩
    · rw [e.pc,prev.pc,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
    · rw [Nat.mul_succ]
      exact prev.reading.step e

theorem Cursor.fold_events (h : Related start other) (a : Cursor start l (readAt q) i n k s) (b : Cursor other l (readAt q) i n k t)
    (p : Reading q l i 0 s) (d : Reading q l i 0 t) (allowed : q.allowed l i)
    (j : Nat) (fit : 2*j ≤ q.words) :
    decodedEvents (probeWords j) s = decodedEvents (probeWords j) t ∧ (decodedEvents (probeWords j) s).length ≤ 5*j := by
  induction j with
  | zero => exact ⟨rfl,by simp [probeWords,decodedEvents]⟩
  | succ j ih =>
    obtain ⟨events,lim⟩ := ih (by omega)
    have x := a.fold_words p allowed j (by omega)
    have y := b.fold_words d allowed j (by omega)
    have v := Folded.ready a allowed x (by omega)
    have w := Folded.ready b allowed y (by omega)
    have eq := Cursor.common h a b
    have next := test_public v w (by rw [x.pc,y.pc,eq.1]) (by rw [x.fixed.stack,y.fixed.stack,eq.2])
      (x.reading.addr.trans y.reading.addr.symm)
    unfold testEvents at next
    rw [probe_succ,decodedEvents_append,decodedEvents_append]
    refine ⟨congrArg₂ List.append events next,?_⟩
    rw [List.length_append]
    have step := test_bound (runDecoded (probeWords j) s)
    unfold testEvents at step
    omega

#print axioms Folded.ready
#print axioms Cursor.fold_words
#print axioms Cursor.fold_events

end Crypto.BlsPairingCheck.ARM64
