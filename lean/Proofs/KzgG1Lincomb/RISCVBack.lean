import Proofs.KzgG1Lincomb.RISCVReturn
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.RISCVFinish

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

def back (op : Site) := site op + 4
def copyIndex (op : Site) := back op + 2
def afterSite (op : Site) := copyIndex op + 26

variable {op : Site}

theorem copyOK (h : Addition op) : Crypto.RISCV64.Linked.checkFragment referenceImages () (back op) bucketCopy = true := by
  cases op
  · exact False.elim (h rfl)
  · exact fragments.bucketCopyOK
  · rw [← runningCopy_eq]; exact fragments.runningCopyOK
  · rw [← partialCopy_eq]; exact fragments.partialCopyOK
  · rw [← totalCopy_eq]; exact fragments.totalCopyOK
  · rw [← twiceCopy_eq]; exact fragments.twiceCopyOK

theorem wordOK (h : Addition op) : Crypto.RISCV64.Linked.checkFragment referenceImages () (copyIndex op) bucketWord = true := by
  cases op
  · exact False.elim (h rfl)
  · exact fragments.bucketWordOK
  · rw [← runningWord_eq]; exact fragments.runningWordOK
  · rw [← partialWord_eq]; exact fragments.partialWordOK
  · rw [← totalWord_eq]; exact fragments.totalWordOK
  · rw [← twiceWord_eq]; exact fragments.twiceWordOK

structure Rejoin (op : Site) (w : Session) (b : Bool) (s t : CPU) : Prop
    extends w.Quiet b s t (copyIndex op) where
  path : w.Parent b s (observations bucketCopy s) t
  memory : t.mem = s.mem
  cursor : t.reg 22#5 = s.reg 22#5
  win : t.reg 23#5 = s.reg 23#5
  dest : t.reg 24#5 = s.reg 24#5
  scalars : t.reg 25#5 = s.reg 25#5
  zero : t.reg 5#5 = 0#64

theorem Here.rejoin (h : w.Here b s (back op)) (z : w.Shared) (add : Addition op) :
    w.Rejoin op b s (execute bucketCopy s) := by
  obtain ⟨memory,pos,stack,result,points,count,buf,temp,cursor,win,dest,scalars,zero⟩ := bucketCopy_effect s
  have path := h.active.ready.path (copyOK add) h.pc (bucketCopy_grants)
  have active := h.active.same path memory
  have location : (execute bucketCopy s).pc = w.base + word (copyIndex op) := by
    rw [pos,h.pc,BitVec.add_assoc,copyIndex,word,word,BitVec.ofNat_add] <;> rfl
  exact ⟨⟨⟨⟨active,trivial,stack.trans h.stack,
    result.trans h.result, points.trans h.points, count.trans h.count, buf.trans h.buf, temp.trans h.temp⟩,
    location⟩,by intro p hp; unfold view;rw [memory]⟩,path,
    memory,
    cursor,
    win,
    dest,
    scalars,
    zero⟩

theorem Family.resumeCopy (a : Family w) (z : w.Shared) (add : Addition op) (h : ∀ b, w.Here b (S b) (back op)) :
    ∃ T, a.Travel S T 1 ∧ ∀ b, w.Rejoin op b (S b) (T b) := by
  have next (b : Bool) := (h b).rejoin z add
  have l := h false
  have r := h true
  have eq := bucketCopy_public (l.pcEq r)
  exact ⟨_,a.local_path (S := S) (T := fun b => execute bucketCopy (S b))
    (events := fun b => observations bucketCopy (S b)) (fun b => (next b).path) eq.1 (le_of_eq eq.2),next⟩


namespace Family

structure Staged (w : Session) (b : Bool) (s : CPU) (op : Site) (c : Cursor) (j k : Nat) (x y : Point) : Prop
    extends Gate w b s (site op) j k where
  params : Params w.req w.frame c op s
  ptr : pointer s = (w.req.place (op.index c)).base
  left : HasPoint (view s) (op.first w.req w.frame c) x
  right : HasPoint (view s) (op.second w.req w.frame c) y

theorem insert (a : Family w) (z : w.Shared) (permit : w.Permission) (svc : a.Callees)
    {x y : Bool → Point} (add : Addition op) (hc : c.Valid w.req.n op) (hi : op.index c < 258)
    (h : ∀ b, Staged w b (S b) op c i k (x b) (y b)) :
    ∃ V, a.Travel S V (a.cost+132) ∧ (∀ b, Gate w b (V b) (afterSite op) i k) ∧
      a.model.Write S V (op.index c) (fun b => G1.add (x b) (y b)) := by
  have input (b : Bool) : ChildInputs w.req w.frame c (view (S b)) op := by
    rw [ChildInputs,if_neg add]
    exact ⟨point_input (h b).left,point_input (h b).right⟩
  obtain ⟨T,p,t⟩ := a.call z permit svc (S := S) op hc
    (fun b => (h b).toHere) (fun b => (h b).params) input
  have frame (b : Bool) : Frame w.frame w.req.temp (view (S b)) (view (T b)) := by
    have g := (t b).frame
    rw [Site.dest,if_neg add] at g
    exact g
  obtain ⟨U,q,u⟩ := a.resumeCopy z add (S := T) (fun b => (t b).toHere)
  let job : Job w := ⟨.bucket,copyIndex op,w.req.temp,w.req.place (op.index c),
    w.layout.temp.valid,rfl,w.layout.temp.aligned,w.layout.place hi,w.layout.temp_place hi,
    wordOK add⟩
  have beg (b : Bool) : w.Begin job b (U b) := by
    refine ⟨(u b).toHere,(u b).temp,?_,(u b).zero,fun p hp =>
      (u b).active.ready.read p (w.layout.temp.readable p hp)⟩
    exact (u b).dest.trans ((t b).ptr.trans (h b).ptr)
  obtain ⟨V,r,v⟩ := a.transfer z job beg (w.layout.place_stack hi)
  have keep : w.Stable S U :=
    (show w.Stable S T from fun _ hj b _ g => w.layout.keep_add hj (frame b) g).trans
      (Quiet.stable (fun b => (u b).toQuiet))
  have val (b : Bool) : HasPoint (view (U b)) w.req.temp (G1.add (x b) (y b)) := by
    unfold view
    rw [(u b).memory]
    exact added add (h b).left (h b).right (t b).value
  refine ⟨V,?_,?_,a.compose (U := V) keep (written hi _ val (fun b => (v b).copied))
    (fun _ _ _ _ g => g) hi⟩
  · obtain ⟨e,path,le⟩ := (p.join q).join r
    exact ⟨e,path,by omega⟩
  intro b
  exact ⟨(v b).toHere,(v b).cursor.trans ((u b).cursor.trans ((t b).cur.trans (h b).cur)),
    (v b).win.trans ((u b).win.trans ((t b).win.trans (h b).win)),
    (v b).run ((u b).scalars.trans ((t b).run (h b).run)),
    ((u b).preserves ((h b).conv.add w.layout (frame b))).write w.layout hi (v b).copied.frame⟩

#print axioms insert
end Family
end Session
end Crypto.Kzg.G1Lincomb.RISCV64
