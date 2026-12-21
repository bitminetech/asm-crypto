import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Arena (Roots VectorAt permuted Reduced)
open Scatter (Tables)
attribute [local irreducible] move permuted gaps

def At (c : Context) (b : Block) (s : CPU) := s.pc = c.base + BitVec.ofNat 64 (offset b)

structure Frame (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (s : CPU) : Prop extends Parsed l v u ys s where
  image : Installed c s
  base : s.reg 27 = (area l v .missing).base
  ext : s.reg 26 = (area l v .extended).base
  roots : Roots l v s.mem
  values : VectorAt l v .extended s.mem (permuted v ys.toArray)
  reduced : Reduced l v s.mem

structure ListAt (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Frame c l v u ys s where
  stored : Stores l v (gaps v i) s.mem
  length : (s.reg 8).toNat = (gaps v i).size

structure Row (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends ListAt c l v u ys i s where
  ci : (s.reg 13).toNat = i

structure Cursor (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i j : Nat) (s : CPU) : Prop extends Row c l v u ys i s where
  index : (s.reg 14).toNat = j

theorem Frame.step (h : Frame c l v u ys s) (e : Stable s t)
    (image : Installed c t)
    (f : Impact l v (stack u) .missing s.mem t.mem) :
    Frame c l v u ys t := by
  obtain ⟨eq,n,b,x⟩ := e
  have room := h.table.room
  exact ⟨h.toParsed.move (Transform.update h.toHeld eq n f) f (by decide),
    image,b.trans h.base,x.trans h.ext,f.roots room (by decide) h.roots,
    f.vector (a := .extended) room (by decide) rfl h.values,f.reduced room (by decide) h.reduced⟩

theorem ListAt.same (h : ListAt c l v u ys i s) (e : Stable s t)
    (m : t.mem = s.mem) (len : t.reg 8 = s.reg 8) : ListAt c l v u ys i t := by
  have f : Impact l v (stack u) .missing s.mem t.mem :=
    ⟨fun q _ _ _ => by rw [m]⟩
  exact ⟨h.toFrame.step e (Blocks.sameImage h.image m) f,
    by rw [m]; exact h.stored,by rw [len,h.length]⟩

theorem Row.same (h : Row c l v u ys i s) (e : Keep s t) : Row c l v u ys i t :=
  ⟨h.toListAt.same e.1 e.2.1 e.2.2.2,by rw [e.2.2.1,h.ci]⟩

theorem Cursor.same (h : Cursor c l v u ys i j s) (e : Keep s t) (ix : t.reg 14 = s.reg 14) :
    Cursor c l v u ys i j t := ⟨h.toRow.same e,by rw [ix,h.index]⟩

theorem Frame.limit (h : Frame c l v u ys s) :
    (s.reg 23).toNat = v.indices.length := by
  exact h.size.trans h.table.room.ready.lengths

#print axioms Frame.step
#print axioms ListAt.same
#print axioms Row.same
#print axioms Cursor.same
#print axioms Frame.limit
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
