import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Arena (Roots VectorAt permuted Reduced)
open Scatter (Tables)
attribute [local irreducible] move permuted gaps

def At (c : Context) (b : Block) (s : State) := s.pc = c.base + BitVec.ofNat 64 (offset b)

structure Frame (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop extends Parsed l v u ys s where
  image : Installed c s
  mapped : Mapped u.mem s.mem
  roots : Roots l v s.mem
  values : VectorAt l v .extended s.mem (permuted v ys.toArray)
  reduced : Reduced l v s.mem

structure ListAt (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) : Prop extends Frame c l v u ys s where
  stored : Stores l v (gaps v i) s.mem
  length : (s.readReg64 .x15).toNat = (gaps v i).size

structure Row (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) : Prop extends ListAt c l v u ys i s where
  ci : (s.readReg64 .x26).toNat = i

structure Cursor (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i j : Nat) (s : State) : Prop extends Row c l v u ys i s where
  index : (s.readReg64 .x9).toNat = j

theorem Frame.step (h : Frame c l v u ys s) (e : Stable s t)
    (image : Installed c t) (mapped : Mapped u.mem t.mem)
    (f : Impact l v (stack u) .missing s.mem t.mem) :
    Frame c l v u ys t := by
  obtain ⟨eq,n,live⟩ := e
  have room := h.table.room
  exact ⟨h.toParsed.move (Transform.update h.toHeld eq n (live.trans h.live) f) f (by decide),
    image,mapped,f.roots room (by decide) h.roots,
    f.vector (a := .extended) room (by decide) rfl h.values,f.reduced room (by decide) h.reduced⟩

theorem ListAt.same (h : ListAt c l v u ys i s) (e : Stable s t)
    (m : t.mem = s.mem) (len : t.readReg64 .x15 = s.readReg64 .x15) : ListAt c l v u ys i t := by
  have f : Impact l v (stack u) .missing s.mem t.mem :=
    ⟨fun q _ _ _ => by rw [m]⟩
  exact ⟨h.toFrame.step e (Blocks.sameImage h.image m) (by rw [m]; exact h.mapped) f,
    by rw [m]; exact h.stored,by rw [len,h.length]⟩

theorem Row.same (h : Row c l v u ys i s) (e : Keep s t) : Row c l v u ys i t :=
  ⟨h.toListAt.same e.1 e.2.1 e.2.2.2,by rw [e.2.2.1,h.ci]⟩

theorem Cursor.same (h : Cursor c l v u ys i j s) (e : Keep s t) (ix : t.readReg64 .x9 = s.readReg64 .x9) :
    Cursor c l v u ys i j t := ⟨h.toRow.same e,by rw [ix,h.index]⟩

theorem Frame.limit (h : Frame c l v u ys s) :
    (s.readReg64 .x25).toNat = v.indices.length := by
  exact h.size.trans h.table.room.ready.lengths

#print axioms Frame.step
#print axioms ListAt.same
#print axioms Row.same
#print axioms Cursor.same
#print axioms Frame.limit
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
