import Proofs.KzgG1Lincomb.RISCVLook
import Proofs.KzgG1Lincomb.RISCVInit
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.RISCVLatch
import Proofs.KzgG1Lincomb.RISCVEnter
import Proofs.KzgG1Lincomb.RISCVRead


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z


theorem toClear (h : ∀ b, w.Here b (S b) 172)
    (win : ∀ b, (S b).reg 23#5 = word k) (run : ∀ b, running w.req (S b))
    (conv : ∀ b, Converted w.req w.vector (view (S b)) w.req.n) :
    ∃ T, a.Travel S T 4 ∧ (∀ b, w.At b (T b) (.clear k 1)) ∧ w.Stable S T := by
  obtain ⟨T,⟨e,p,r⟩,t⟩ := a.doClearStart z h
  refine ⟨T,⟨e,p,by omega⟩,?_,(Quiet.stable (fun b => (t b).toQuiet))⟩
  intro b
  refine ⟨(t b).toHere,⟨(t b).cursor,(t b).win.trans (win b),
    (t b).scalars.trans (run b),?_⟩,(t b).preserves (conv b)⟩
  rw [(t b).literal,(h b).pc,BitVec.add_assoc];rfl

theorem scan (i : Fin w.req.n) (hk : k < 32) (h : ∀ b, w.At b (S b) (.scan k i.val)) :
    a.model.Stay S (if (byte w.vector k i).val ≠ 0 then .clear k 1
      else if i.val+1 < w.req.n then .scan k (i.val+1) else afterScan k) := by
  by_cases digit : (byte w.vector k i).val ≠ 0
  · rw [if_pos digit]
    obtain ⟨T,p,t,_⟩ := a.lookScanDigit z (off := 172) i hk h (if_pos digit)
    obtain ⟨U,q,g,u⟩ := a.toClear z (S := T) (k := k) (fun b => (t b).toHere)
      (fun b => (t b).win.trans (h b).mark.2.1)
      (fun b => (t b).scalars.trans (h b).mark.2.2)
      (fun b => (t b).preserves (h b).converted)
    exact ⟨U,(p.join q).route (by omega),g,(Quiet.stable (fun b => (t b).toQuiet)).trans u⟩
  rw [if_neg digit]
  obtain ⟨T,p,t,_⟩ := a.lookScanDigit z (off := 160) i hk h (if_neg digit)
  have step (b : Bool) : (T b).reg 22#5 + 1#64 = word (i.val+1) :=
    (congrArg (· + 1#64) ((t b).cursor.trans (h b).mark.1)).trans
      (cursor_inc (lt_trans i.isLt (SessionLimit w)))
  have le := SessionLimit w
  have lt : word (i.val+1) < word w.req.n ↔ i.val+1 < w.req.n := word_lt (by omega) le
  have win (b : Bool) : (T b).reg 23#5 = word k := (t b).win.trans (h b).mark.2.1
  have run (b : Bool) : running w.req (T b) := (t b).scalars.trans (h b).mark.2.2
  have conv (b : Bool) : Converted w.req w.vector (view (T b)) w.req.n :=
    (t b).preserves (h b).converted
  split
  · rename_i more
    obtain ⟨U,q,u⟩ := a.doScanNext z (S := T) (off := 144)
      (fun b => (t b).toHere) (by
        intro b;rw [step,(t b).count,if_pos (lt.mpr more),BitVec.add_assoc];rfl)
    exact ⟨U,(p.join q).route (by omega),fun b => ⟨(u b).toHere,
      ⟨(u b).cursor.trans (step b),(u b).win.trans (win b),(u b).scalars.trans (run b)⟩,
      (u b).preserves (conv b)⟩,(Quiet.stable (fun b => (t b).toQuiet)).trans (Quiet.stable (fun b => (u b).toQuiet))⟩
  · rename_i last
    obtain ⟨U,q,u⟩ := a.doScanNext z (S := T) (off := 166)
      (fun b => (t b).toHere) (by
        intro b;rw [step,(t b).count,if_neg (mt lt.mp last),BitVec.add_assoc];rfl)
    have win' (b : Bool) : (U b).reg 23#5 = word k := (u b).win.trans (win b)
    unfold afterScan
    split
    · rename_i done
      obtain ⟨V,r,v⟩ := a.doScanMore z (S := U) (off := 170)
        (fun b => (u b).toHere) (by
          intro b;rw [win',done,if_neg (by intro e;exact e rfl),BitVec.add_assoc];rfl)
      obtain ⟨W,o,g⟩ := a.doScanEnd z (S := V) (fun b => (v b).toHere)
      exact ⟨W,(((p.join q).join r).join o).route (by omega),fun b => ⟨(g b).toHere,trivial,empty _⟩,
        (((Quiet.stable (fun b => (t b).toQuiet)).trans (Quiet.stable (fun b => (u b).toQuiet))).trans (Quiet.stable (fun b => (v b).toQuiet))).trans (Quiet.stable (fun b => (g b).toQuiet))⟩
    · rename_i nz
      obtain ⟨V,r,v⟩ := a.doScanMore z (S := U) (off := 140)
        (fun b => (u b).toHere) (by
          intro b;rw [win',if_pos (mt (word_zero (by omega : k < 2^64)).mp nz),BitVec.add_assoc];rfl)
      obtain ⟨W,o,g⟩ := a.doScanWindow z (S := V) (fun b => (v b).toHere)
      refine ⟨W,(((p.join q).join r).join o).route (by omega),?_,
        (((Quiet.stable (fun b => (t b).toQuiet)).trans (Quiet.stable (fun b => (u b).toQuiet))).trans (Quiet.stable (fun b => (v b).toQuiet))).trans (Quiet.stable (fun b => (g b).toQuiet))⟩
      intro b
      refine ⟨(g b).toHere,⟨(g b).cursor,?_,(g b).scalars.trans ((v b).scalars.trans ((u b).scalars.trans (run b)))⟩,
        (g b).preserves ((v b).preserves ((u b).preserves (conv b)))⟩
      rw [(g b).win,(v b).win,win',cursor_dec (by omega : 0 < k)]

#print axioms scan

end Family
end Session
end Crypto.Kzg.G1Lincomb.RISCV64
