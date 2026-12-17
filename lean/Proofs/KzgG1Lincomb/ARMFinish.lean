import Proofs.KzgG1Lincomb.ARMScan
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMLatch
import Proofs.KzgG1Lincomb.ARMEnter
import Proofs.KzgG1Lincomb.ARMRead


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z


structure Gate (w : Session) (b : Bool) (s : State) (off j k : Nat) : Prop extends w.Here b s off where
  cur : s.readReg64 .x24 = word j
  win : (s).readReg64 .x25 = word k
  run : running w.req s
  conv : Converted w.req w.vector (view s) w.req.n

def Finish (a : Family w) (S : States) (p : Phase) := ∃ T, a.Travel S T 24 ∧
  (∀ b, w.At b (T b) p) ∧ w.Stable S T

omit z in
theorem Travel.cap {a : Family w} {n : Nat} (h : a.Travel S T n) (le : n ≤ 24) : a.Travel S T 24 := by
  obtain ⟨e,p,g⟩ := h
  exact ⟨e,p,g.trans le⟩

theorem finishBucket (i : Fin w.req.n) (h : ∀ b, Gate w b (S b) 304 i.val k) :
    a.Finish S (afterBucket w.req.n k i.val) := by
  have le := SessionLimit w
  have step (b : Bool) : (S b).readReg64 .x24 + 1#64 = word (i.val+1) :=
    (congrArg (· + 1#64) (h b).cur).trans (cursor_inc (by omega))
  have lt : word (i.val+1) < word w.req.n ↔ i.val+1 < w.req.n := word_lt (by omega) le
  unfold afterBucket
  split
  · rename_i more
    obtain ⟨T,p,t⟩ := a.doBucketNext z (S := S) (off := 244)
      (fun b => (h b).toHere) (by
        intro b;rw [step,(h b).count,if_pos (lt.mpr more),BitVec.add_assoc];rfl)
    exact ⟨T,p.cap (by decide),fun b => ⟨(t b).toHere,
      ⟨(t b).cursor.trans (step b),(t b).win.trans (h b).win,(t b).scalars.trans (h b).run⟩,
      (t b).preserves (h b).conv⟩,(Quiet.stable (fun b => (t b).toQuiet))⟩
  · rename_i last
    obtain ⟨T,p,t⟩ := a.doBucketNext z (S := S) (off := 316)
      (fun b => (h b).toHere) (by
        intro b;rw [step,(h b).count,if_neg (mt lt.mp last),BitVec.add_assoc];rfl)
    obtain ⟨U,q,u⟩ := a.doRunningStart z (S := T) (fun b => (t b).toHere)
    exact ⟨U,(p.join q).cap (by decide),fun b => ⟨(u b).toHere,⟨(u b).cursor,
      (u b).win.trans ((t b).win.trans (h b).win),(u b).scalars.trans ((t b).scalars.trans (h b).run)⟩,
      (u b).preserves ((t b).preserves (h b).conv)⟩,(Quiet.stable (fun b => (t b).toQuiet)).trans (Quiet.stable (fun b => (u b).toQuiet))⟩

theorem skip (i : Fin w.req.n) (hk : k < 32) (zero : (byte w.vector k i).val = 0)
    (h : ∀ b, w.At b (S b) (.bucket k i.val)) : a.model.Stay S (afterBucket w.req.n k i.val) := by
  obtain ⟨T,p,t,_⟩ := a.lookBucketDigit z (off := 304) i hk h (if_pos zero)
  obtain ⟨U,q,u,same⟩ := a.finishBucket z (S := T) (k := k) i
    (fun b => ⟨(t b).toHere,(t b).cursor.trans (h b).mark.1,(t b).win.trans (h b).mark.2.1,
      (t b).scalars.trans (h b).mark.2.2,(t b).preserves (h b).converted⟩)
  exact ⟨U,(p.join q).route (by omega),u,(Quiet.stable (fun b => (t b).toQuiet)).trans same⟩

theorem finishTotal (hk : k < 32) (h : ∀ b, Gate w b (S b) 464 i k) :
    a.Finish S (afterCombine k) := by
  unfold afterCombine
  split
  · rename_i done
    obtain ⟨T,p,t⟩ := a.doTotalGuard z (S := S) (off := 532)
      (fun b => (h b).toHere) (by
        intro b;rw [(h b).win,done,if_pos (by rfl),BitVec.add_assoc];rfl)
    exact ⟨T,p.cap (by decide),fun b => ⟨(t b).toHere,trivial,empty _⟩,(Quiet.stable (fun b => (t b).toQuiet))⟩
  · rename_i nz
    obtain ⟨T,p,t⟩ := a.doTotalGuard z (S := S) (off := 468)
      (fun b => (h b).toHere) (by
        intro b;rw [(h b).win,if_neg (mt (word_zero (by omega : k < 2^64)).mp nz),BitVec.add_assoc];rfl)
    obtain ⟨U,q,u⟩ := a.doTwiceStart z (S := T) (fun b => (t b).toHere)
    refine ⟨U,(p.join q).cap (by decide),?_,(Quiet.stable (fun b => (t b).toQuiet)).trans (Quiet.stable (fun b => (u b).toQuiet))⟩
    intro b
    refine ⟨(u b).toHere,⟨(u b).cursor,?_,(u b).scalars.trans ((t b).scalars.trans (h b).run)⟩,
      (u b).preserves ((t b).preserves (h b).conv)⟩
    rw [window,(u b).win,(t b).win,(h b).win,cursor_dec (by omega : 0 < k)]


theorem finishPartial {d : Nat} (lo : 1 ≤ d) (hi : d < 256)
    (h : ∀ b, Gate w b (S b) 412 d k) :
    a.Finish S (afterPartial k d) := by
  have step (b : Bool) : (S b).readReg64 .x24 + (-1#64) = word (d-1) :=
    (congrArg (· + (-1#64)) (h b).cur).trans (cursor_dec lo)
  have eq : word (d-1) = 0#64 ↔ d = 1 := (word_zero (by omega : d-1 < 2^64)).trans (by omega)
  unfold afterPartial
  split
  · rename_i last
    obtain ⟨T,p,t⟩ := a.doRunningNext z (S := S) (off := 420)
      (fun b => (h b).toHere) (by
        intro b;rw [step,if_neg (not_not.mpr (eq.mpr last)),BitVec.add_assoc];rfl)
    exact ⟨T,p.cap (by decide),fun b => ⟨(t b).toHere,⟨(t b).win.trans (h b).win,
      (t b).scalars.trans (h b).run,(t b).cursor.trans ((step b).trans (eq.mpr last))⟩,(t b).preserves (h b).conv⟩,(Quiet.stable (fun b => (t b).toQuiet))⟩
  · rename_i more
    obtain ⟨T,p,t⟩ := a.doRunningNext z (S := S) (off := 320)
      (fun b => (h b).toHere) (by
        intro b;rw [step,if_pos (mt eq.mp more),BitVec.add_assoc];rfl)
    exact ⟨T,p.cap (by decide),fun b => ⟨(t b).toHere,
      ⟨(t b).cursor.trans (step b),(t b).win.trans (h b).win,(t b).scalars.trans (h b).run⟩,
      (t b).preserves (h b).conv⟩,(Quiet.stable (fun b => (t b).toQuiet))⟩

theorem finishTwice {d : Nat} (lo : 1 ≤ d) (hi : d < 256)
    (h : ∀ b, Gate w b (S b) 520 d k) :
    a.Finish S (if d = 1 then .clear k 1 else .twice k (d-1)) := by
  have step (b : Bool) : (S b).readReg64 .x24 + (-1#64) = word (d-1) :=
    (congrArg (· + (-1#64)) (h b).cur).trans (cursor_dec lo)
  have eq : word (d-1) = 0#64 ↔ d = 1 := (word_zero (by omega : d-1 < 2^64)).trans (by omega)

  split
  · rename_i last
    obtain ⟨T,p,t⟩ := a.doTwiceNext z (S := S) (off := 528)
      (fun b => (h b).toHere) (by
        intro b;rw [step,if_neg (not_not.mpr (eq.mpr last)),BitVec.add_assoc];rfl)
    obtain ⟨U,q,u⟩ := a.doRestart z (S := T) (fun b => (t b).toHere)
    have win (b : Bool) : (U b).readReg64 .x25 = word k := by
      exact (u b).win.trans ((t b).win.trans (h b).win)
    obtain ⟨V,r,v,same⟩ := a.toClear z (S := U) (fun b => (u b).toHere) win
      (fun b => (u b).scalars.trans ((t b).scalars.trans (h b).run))
      (fun b => (u b).preserves ((t b).preserves (h b).conv))
    exact ⟨V,((p.join q).join r).cap (by decide),v,((Quiet.stable (fun b => (t b).toQuiet)).trans (Quiet.stable (fun b => (u b).toQuiet))).trans same⟩
  · rename_i more
    obtain ⟨T,p,t⟩ := a.doTwiceNext z (S := S) (off := 476)
      (fun b => (h b).toHere) (by
        intro b;rw [step,if_pos (mt eq.mp more),BitVec.add_assoc];rfl)
    exact ⟨T,p.cap (by decide),fun b => ⟨(t b).toHere,
      ⟨(t b).cursor.trans (step b),(t b).win.trans (h b).win,(t b).scalars.trans (h b).run⟩,
      (t b).preserves (h b).conv⟩,(Quiet.stable (fun b => (t b).toQuiet))⟩

#print axioms finishTwice

end Family
end Session
end Crypto.Kzg.G1Lincomb.ARM64
