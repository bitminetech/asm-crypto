import Proofs.BlsPairingCheck.ARMProbeFold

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


theorem Cursor.stationary {off : Nat} (h : Cursor start l off i n k s) :
    Across start l i n k off s [] s :=
  ⟨⟨.nil _ h.active.live,h.active,.refl _,.refl _ _ _⟩,rfl,h⟩

theorem probe_size (q : Probe) : 2*(probeCount q) = q.words ∧
    BitVec.ofNat 64 (readAt q) + BitVec.ofNat 64 (12 * probeCount q) =
      BitVec.ofNat 64 (compareAt q) ∧ 5 * probeCount q ≤ 330 := by
  cases q <;> decide +kernel

theorem Cursor.read_all (h : Cursor start l (readAt q) i n k s)
    (c : Reading q l i 0 s) (allowed : q.allowed l i) :
    let t := runDecoded (probeWords (probeCount q)) s
    Across start l i n k (compareAt q) s (decodedEvents (probeWords (probeCount q)) s) t ∧ Reading q l i q.words t := by
  have sz := probe_size q
  have eff := h.fold_words c allowed (probeCount q) (le_of_eq sz.1)
  have run : Path start.pc s (decodedEvents (probeWords (probeCount q)) s) (runDecoded (probeWords (probeCount q)) s) :=
    fragment_exact (h.active.placed .wrapper) (probe_checked q).2.1 h.pc (eff.fixed.live.trans h.active.live)
  have imp : Impact l (stack start) (memory s) (memory (runDecoded (probeWords (probeCount q)) s)) := by
    rw [eff.same]
    exact .refl _ _ _
  have step : Motion start l s (decodedEvents (probeWords (probeCount q)) s) (runDecoded (probeWords (probeCount q)) s) :=
    ⟨run,h.active.advance run eff.fixed imp.keeps,eff.fixed,imp⟩
  refine ⟨⟨step,eff.same,h.advance step ?_ eff.ptrs⟩,sz.1 ▸ eff.reading⟩
  rw [eff.pc,h.pc,BitVec.add_assoc,sz.2.1]

theorem Cursor.read_pair (h : Related start other) (a : Cursor start l (readAt q) i n k s) (b : Cursor other l (readAt q) i n k t)
    (p : Reading q l i 0 s) (d : Reading q l i 0 t) (allowed : q.allowed l i) :
    ∃ u z es, es.length ≤ 330 ∧
      Across start l i n k (compareAt q) s es u ∧ Across other l i n k (compareAt q) t es z ∧
      Reading q l i q.words u ∧ Reading q l i q.words z := by
  have sz := probe_size q
  obtain ⟨same,bound⟩ := Cursor.fold_events h a b p d allowed (probeCount q) (le_of_eq sz.1)
  obtain ⟨x,y⟩ := a.read_all p allowed
  obtain ⟨u,v⟩ := b.read_all d allowed
  rw [← same] at u
  exact ⟨_,_,_,bound.trans sz.2.2,x,u,y,v⟩

#print axioms Cursor.stationary
#print axioms probe_size
#print axioms Cursor.read_all
#print axioms Cursor.read_pair

end Crypto.BlsPairingCheck.ARM64
