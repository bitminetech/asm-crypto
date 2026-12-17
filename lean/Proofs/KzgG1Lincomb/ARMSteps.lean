import Proofs.KzgG1Lincomb.ARMBack
import Proofs.KzgG1Lincomb.ARMClear
import Proofs.KzgG1Lincomb.ARMConvert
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


variable (permit : w.Permission) (svc : a.Callees)
include permit svc

private theorem putAt {d : Nat} (entry : Fin w.req.n) (hk : k < 32) (eq : (byte w.vector k entry).val = d)
    (h : ∀ b, w.At b (S b) (.bucket k entry.val)) (x : Bool → Point)
    (left : ∀ b, a.model.has S d b (x b)) (dn : 0 < d) (db : d < 256) :
    a.model.Move S (afterBucket w.req.n k entry.val) d (fun b => G1.add (x b) ((a.model.p b)[entry.val])) := by
  let c : Cursor := ⟨k,entry.val,d⟩
  have ne : (byte w.vector k entry).val ≠ 0 := eq.symm ▸ Nat.ne_of_gt dn
  obtain ⟨D,p0,g,digit⟩ := a.lookBucketDigit z (off := 256) entry hk h (if_neg ne)
  obtain ⟨T,p,t⟩ := a.doBucketArgs z (S := D) (fun b => (g b).toHere)
  have same : w.Stable S T := (Quiet.stable (fun b => (g b).toQuiet)).trans (Quiet.stable (fun b => (t b).toQuiet))
  have valid : c.Valid w.req.n .bucket := ⟨entry.isLt,dn,db⟩
  have staged (b : Bool) : Staged w b (T b) .bucket c entry.val k (x b) ((a.model.p b)[entry.val]) := by
    have cur : (D b).readReg64 .x24 = word entry.val := ((g b).cursor.trans (h b).mark.1)
    have fst : (T b).readReg64 .x0 = (w.req.place d).base := by
      rw [(t b).first]
      rw [digit,eq,(g b).temp,cursor_mul,BitVec.add_comm,place_base _ dn] <;> rfl
    have snd : (T b).readReg64 .x1 = (Crypto.Kzg.G1Fft.pointSlot w.req.data entry.val).base := by
      rw [(t b).second]
      rw [cur,cursor_mul,(g b).points,BitVec.add_comm] <;> rfl
    have ptr : pointer (T b) = (w.req.place d).base :=
      (t b).dest.trans ((t b).first.symm.trans fst)
    exact ⟨⟨(t b).toHere,(t b).cursor.trans cur,(t b).win.trans ((g b).win.trans (h b).mark.2.1),
      (t b).scalars.trans ((g b).scalars.trans (h b).mark.2.2),(t b).preserves ((g b).preserves (h b).converted)⟩,
      ⟨fst,snd,fun _ => (t b).third.trans (g b).temp⟩,ptr,
      same _ (show d < 258 from lt_trans db (by decide)) b _ (left b),(t b).active.intact.point w.layout.toLayout (w.inputs b) entry⟩
  obtain ⟨U,q,u,write⟩ := a.insert z permit svc (S := T) (x := x) (y := (fun b => (a.model.p b)[entry.val]))
    (op := .bucket) (c := c) (i := entry.val) (k := k) (by intro eq;cases eq) valid (show d < 258 from lt_trans db (by decide)) staged
  obtain ⟨V,r,v,post⟩ := a.finishBucket z (S := U) (k := k) entry u
  exact ⟨V,(((p0.join p).join q).join r).route (by omega),v,a.compose same write post (show d < 258 from lt_trans db (by decide))⟩

theorem put (entry : Fin w.req.n) (hk : k < 32) (ne : (byte w.vector k entry).val ≠ 0)
    (h : ∀ b, w.At b (S b) (.bucket k entry.val)) (x : Bool → Point)
    (left : ∀ b, a.model.has S (byte w.vector k entry).val b (x b)) :
    a.model.Move S (afterBucket w.req.n k entry.val) (byte w.vector k entry).val (fun b => G1.add (x b) ((a.model.p b)[entry.val])) := by
  exact a.putAt z permit svc entry hk rfl h x left (Nat.pos_of_ne_zero ne) (byte w.vector k entry).isLt

theorem runBucket {d : Nat} (hk : k < 32) (lo : 1 ≤ d) (hi : d < 256)
    (h : ∀ b, w.At b (S b) (.running k d)) (x y : Bool → Point)
    (left : ∀ b, a.model.has S 256 b (x b))
    (right : ∀ b, a.model.has S d b (y b)) :
    a.model.Move S (.accumulate k d) 256 (fun b => G1.add (x b) (y b)) := by
  let c : Cursor := ⟨k,d,d⟩
  obtain ⟨T,p,t⟩ := a.doRunningArgs z (S := S) (fun b => (h b).toHere)
  have same : w.Stable S T := (Quiet.stable (fun b => (t b).toQuiet))
  have valid : c.Valid w.req.n .running := ⟨lo,hi⟩
  have staged (b : Bool) : Staged w b (T b) .running c d k (x b) (y b) := by
    have cur : (S b).readReg64 .x24 = word d := (h b).mark.1
    have base : (S b).readReg64 .x27 = w.req.temp.base + 36864#64 := (h b).mark.2.2
    have fst : (T b).readReg64 .x0 = (w.req.place 256).base := by
      rw [(t b).first]
      rw [base,place_base _ (by decide : 0 < 256)] <;> rfl
    have snd : (T b).readReg64 .x1 = (w.req.place d).base := by
      rw [(t b).second]
      rw [cur,cursor_mul,(h b).temp,BitVec.add_comm,place_base _ lo] <;> rfl
    have ptr : pointer (T b) = (w.req.place 256).base :=
      (t b).dest.trans ((t b).first.symm.trans fst)
    exact ⟨⟨(t b).toHere,(t b).cursor.trans cur,(t b).win.trans (h b).mark.2.1,
      (t b).scalars.trans (h b).mark.2.2,(t b).preserves (h b).converted⟩,
      ⟨fst,snd,fun _ => (t b).third.trans (h b).temp⟩,ptr,
      same _ (show 256 < 258 by decide) b _ (left b),same _ (show d < 258 by omega) b _ (right b)⟩
  obtain ⟨U,q,u,write⟩ := a.insert z permit svc (S := T) (x := x) (y := y)
    (op := .running) (c := c) (i := d) (k := k) (by intro eq;cases eq) valid (show 256 < 258 by decide) staged
  exact ⟨U,(p.join q).route (by omega),fun b => ⟨(u b).toHere,⟨(u b).cur,(u b).win,(u b).run⟩,(u b).conv⟩,
    a.compose same write (fun _ _ _ _ g => g) (by decide)⟩

theorem accumulate {d : Nat} (hk : k < 32) (lo : 1 ≤ d) (hi : d < 256)
    (h : ∀ b, w.At b (S b) (.accumulate k d)) (x y : Bool → Point)
    (left : ∀ b, a.model.has S 257 b (x b))
    (right : ∀ b, a.model.has S 256 b (y b)) :
    a.model.Move S (afterPartial k d) 257 (fun b => G1.add (x b) (y b)) := by
  let c : Cursor := ⟨k,d,d⟩
  obtain ⟨T,p,t⟩ := a.doPartialArgs z (S := S) (fun b => (h b).toHere)
  have same : w.Stable S T := (Quiet.stable (fun b => (t b).toQuiet))
  have valid : c.Valid w.req.n .sum := ⟨lo,hi⟩
  have staged (b : Bool) : Staged w b (T b) .sum c d k (x b) (y b) := by
    have cur : (S b).readReg64 .x24 = word d := (h b).mark.1
    have base : (S b).readReg64 .x27 = w.req.temp.base + 36864#64 := (h b).mark.2.2
    have fst : (T b).readReg64 .x0 = (w.req.place 257).base := by
      rw [(t b).first]
      rw [base,BitVec.add_assoc,place_base _ (by decide : 0 < 257)] <;> rfl
    have snd : (T b).readReg64 .x1 = (w.req.place 256).base := by
      rw [(t b).second]
      rw [base,place_base _ (by decide : 0 < 256)] <;> rfl
    have ptr : pointer (T b) = (w.req.place 257).base :=
      (t b).dest.trans ((t b).first.symm.trans fst)
    exact ⟨⟨(t b).toHere,(t b).cursor.trans cur,(t b).win.trans (h b).mark.2.1,
      (t b).scalars.trans (h b).mark.2.2,(t b).preserves (h b).converted⟩,
      ⟨fst,snd,fun _ => (t b).third.trans (h b).temp⟩,ptr,
      same _ (show 257 < 258 by decide) b _ (left b),same _ (show 256 < 258 by decide) b _ (right b)⟩
  obtain ⟨U,q,u,write⟩ := a.insert z permit svc (S := T) (x := x) (y := y)
    (op := .sum) (c := c) (i := d) (k := k) (by intro eq;cases eq) valid (show 257 < 258 by decide) staged
  obtain ⟨V,r,v,post⟩ := a.finishPartial z (S := U) (k := k) lo hi u
  exact ⟨V,((p.join q).join r).route (by omega),v,a.compose same write post (show 257 < 258 by decide)⟩

theorem combine (hk : k < 32)
    (h : ∀ b, w.At b (S b) (.combine k)) (x y : Bool → Point)
    (left : ∀ b, a.model.has S 0 b (x b))
    (right : ∀ b, a.model.has S 257 b (y b)) :
    a.model.Move S (afterCombine k) 0 (fun b => G1.add (x b) (y b)) := by
  let c : Cursor := ⟨k,0,0⟩
  obtain ⟨T,p,t⟩ := a.doTotalArgs z (S := S) (fun b => (h b).toHere)
  have same : w.Stable S T := (Quiet.stable (fun b => (t b).toQuiet))
  have valid : c.Valid w.req.n .total := trivial
  have staged (b : Bool) : Staged w b (T b) .total c 0 k (x b) (y b) := by
    have cur : (S b).readReg64 .x24 = word 0 := (h b).mark.2.2
    have base : (S b).readReg64 .x27 = w.req.temp.base + 36864#64 := (h b).mark.2.1
    have fst : (T b).readReg64 .x0 = (w.req.place 0).base := by
      rw [(t b).first]
      exact (h b).result
    have snd : (T b).readReg64 .x1 = (w.req.place 257).base := by
      rw [(t b).second]
      rw [base,BitVec.add_assoc,place_base _ (by decide : 0 < 257)] <;> rfl
    have ptr : pointer (T b) = (w.req.place 0).base :=
      (t b).dest.trans ((t b).first.symm.trans fst)
    exact ⟨⟨(t b).toHere,(t b).cursor.trans cur,(t b).win.trans (h b).mark.1,
      (t b).scalars.trans (h b).mark.2.1,(t b).preserves (h b).converted⟩,
      ⟨fst,snd,fun _ => (t b).third.trans (h b).temp⟩,ptr,
      same _ (show 0 < 258 by decide) b _ (left b),same _ (show 257 < 258 by decide) b _ (right b)⟩
  obtain ⟨U,q,u,write⟩ := a.insert z permit svc (S := T) (x := x) (y := y)
    (op := .total) (c := c) (i := 0) (k := k) (by intro eq;cases eq) valid (show 0 < 258 by decide) staged
  obtain ⟨V,r,v,post⟩ := a.finishTotal z (S := U) (i := 0) hk u
  exact ⟨V,((p.join q).join r).route (by omega),v,a.compose same write post (show 0 < 258 by decide)⟩

theorem twice {d : Nat} (hk : k+1 < 32) (lo : 1 ≤ d) (hi : d ≤ 8)
    (h : ∀ b, w.At b (S b) (.twice k d)) (x : Bool → Point)
    (left : ∀ b, a.model.has S 0 b (x b)) :
    a.model.Move S (if d = 1 then .clear k 1 else .twice k (d-1)) 0 (fun b => G1.add (x b) (x b)) := by
  let c : Cursor := ⟨k,d,d⟩
  obtain ⟨T,p,t⟩ := a.doTwiceArgs z (S := S) (fun b => (h b).toHere)
  have same : w.Stable S T := (Quiet.stable (fun b => (t b).toQuiet))
  have valid : c.Valid w.req.n .twice := trivial
  have staged (b : Bool) : Staged w b (T b) .twice c d k (x b) (x b) := by
    have cur : (S b).readReg64 .x24 = word d := (h b).mark.1
    have fst : (T b).readReg64 .x0 = (w.req.place 0).base := by
      rw [(t b).first]
      exact (h b).result
    have snd : (T b).readReg64 .x1 = (w.req.place 0).base := by
      rw [(t b).second]
      exact (h b).result
    have ptr : pointer (T b) = (w.req.place 0).base :=
      (t b).dest.trans ((t b).first.symm.trans fst)
    exact ⟨⟨(t b).toHere,(t b).cursor.trans cur,(t b).win.trans (h b).mark.2.1,
      (t b).scalars.trans (h b).mark.2.2,(t b).preserves (h b).converted⟩,
      ⟨fst,snd,fun _ => (t b).third.trans (h b).temp⟩,ptr,
      same _ (show 0 < 258 by decide) b _ (left b),same _ (show 0 < 258 by decide) b _ (left b)⟩
  obtain ⟨U,q,u,write⟩ := a.insert z permit svc (S := T) (x := x) (y := x)
    (op := .twice) (c := c) (i := d) (k := k) (by intro eq;cases eq) valid (show 0 < 258 by decide) staged
  obtain ⟨V,r,v,post⟩ := a.finishTwice z (S := U) (k := k) lo (by omega) u
  exact ⟨V,((p.join q).join r).route (by omega),v,a.compose same write post (show 0 < 258 by decide)⟩

theorem steps : a.model.Steps :=
  ⟨fun hk lo hi h => a.clear z hk lo hi h,fun j hk zero h => a.skip z j hk zero h,
    fun j hk ne h x l => a.put z permit svc j hk ne h x l,
    fun hk lo hi h x y l r => a.runBucket z permit svc hk lo hi h x y l r,
    fun hk lo hi h x y l r => a.accumulate z permit svc hk lo hi h x y l r,
    fun hk h x y l r => a.combine z permit svc hk h x y l r,
    fun hk lo hi h v l => a.twice z permit svc hk lo hi h v l⟩
#print axioms steps

end Family
end Session
end Crypto.Kzg.G1Lincomb.ARM64
