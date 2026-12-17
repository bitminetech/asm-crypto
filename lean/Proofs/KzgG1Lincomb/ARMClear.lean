import Proofs.KzgG1Lincomb.ARMInit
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


theorem clear {d : Nat} (_hk : k < 32) (lo : 1 ≤ d) (hi : d < 258)
    (h : ∀ b, w.At b (S b) (.clear k d)) :
    a.model.Move S (if d+1 < 258 then .clear k (d+1) else .bucket k 0) d (fun _ => G1.zero) := by
  obtain ⟨T,p,t⟩ := a.doClearArgs z (S := S) (fun b => (h b).toHere)
  let job : Job w := ⟨.clear,208,w.constant,w.req.place d,z.fixed.valid,rfl,z.aligned,
    w.layout.place hi,z.apart hi,fragments.clearWordOK⟩
  have cur (b : Bool) : (S b).readReg64 .x24 = word d := (h b).mark.1
  have beg (b : Bool) : w.Begin job b (T b) := by
    refine ⟨(t b).toHere,(t b).literal.trans (h b).mark.2.2.2,?_,(t b).zero,(t b).access z⟩
    change (T b).readReg64 .x13 = (w.req.place d).base
    rw [(t b).target,cur,(h b).temp,cursor_mul,BitVec.add_comm,place_base _ lo]
    <;> rfl
  obtain ⟨U,r,u⟩ := a.transfer z job beg (w.layout.place_stack hi)
  have written : a.model.Write S U d (fun _ => G1.zero) := by
    apply a.compose (T := T) (U := U) (Quiet.stable (fun b => (t b).toQuiet)) _ (fun _ _ _ _ v => v) hi
    exact Family.written hi _ (fun b => (t b).toCore.zero z) (fun b => (u b).copied)
  have step (b : Bool) : (U b).readReg64 .x24 + 1#64 = word (d+1) :=
    (congrArg (· + 1#64) ((u b).cursor.trans ((t b).cursor.trans (cur b)))).trans (cursor_inc (by omega))
  have win (b : Bool) : window (U b) = word k :=
    (u b).win.trans ((t b).win.trans (h b).mark.2.1)
  have run (b : Bool) : running w.req (U b) :=
    (u b).run ((t b).scalars.trans (h b).mark.2.2.1)
  have conv (b : Bool) : Converted w.req w.vector (view (U b)) w.req.n :=
    ((t b).preserves (h b).converted).write w.layout hi (u b).copied.frame
  have lt : word (d+1) < 258#64 ↔ d+1 < 258 := word_lt (by omega) (l := 258) (by decide)
  split
  · rename_i more
    obtain ⟨V,q,v⟩ := a.doClearNext z (off := 196) (S := U)
      (fun b => (u b).toHere) (by
        intro b;rw [step,if_pos (lt.mpr more),BitVec.add_assoc];rfl)
    refine ⟨V,((p.join r).join q).route (by omega),?_,
      a.compose (fun _ _ _ _ g => g) written (Quiet.stable (fun b => (v b).toQuiet)) hi⟩
    intro b
    exact ⟨(v b).toHere,⟨(v b).cursor.trans (step b),(v b).win.trans (win b),
      (v b).scalars.trans (run b),(v b).literal.trans (u b).source⟩,(v b).preserves (conv b)⟩
  · rename_i last
    obtain ⟨V,q,v⟩ := a.doClearNext z (off := 240) (S := U)
      (fun b => (u b).toHere) (by
        intro b;rw [step,if_neg (mt lt.mp last),BitVec.add_assoc];rfl)
    obtain ⟨W,m,g⟩ := a.doBucketStart z (S := V) (fun b => (v b).toHere)
    refine ⟨W,(((p.join r).join q).join m).route (by omega),?_,
      a.compose (fun _ _ _ _ g => g) written ((Quiet.stable (fun b => (v b).toQuiet)).trans
        (Quiet.stable (fun b => (g b).toQuiet))) hi⟩
    intro b
    exact ⟨(g b).toHere,⟨(g b).cursor,(g b).win.trans ((v b).win.trans (win b)),
      (g b).scalars.trans ((v b).scalars.trans (run b))⟩,(g b).preserves ((v b).preserves (conv b))⟩

#print axioms clear

end Family
end Session
end Crypto.Kzg.G1Lincomb.ARM64
