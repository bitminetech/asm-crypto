import Proofs.KzgRecoverCellsAndKzgProofs.X86GapTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Arena (Roots VectorAt permuted Reduced)
open Scatter (Tables)
attribute [local irreducible] move permuted gaps

def At (c : Context) (b : Block) (s : Cpu) := s.rip = c.base + BitVec.ofNat 64 (offset b)

structure Frame (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (s : Cpu) : Prop extends Parsed l v u ys s where
  image : Installed c s
  roots : Roots l v (byteView s.mem)
  values : VectorAt l v .extended (byteView s.mem) (permuted v ys.toArray)
  reduced : Reduced l v (byteView s.mem)

structure ListAt (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Frame c l v u ys s where
  stored : Stores l v (gaps v i) (byteView s.mem)
  length : (s.regs.get .r8).toNat = (gaps v i).size

structure Row (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends ListAt c l v u ys i s where
  ci : (s.regs.get .rdx).toNat = i

structure Cursor (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i j : Nat) (s : Cpu) : Prop extends Row c l v u ys i s where
  index : (s.regs.get .rcx).toNat = j

theorem Frame.step (h : Frame c l v u ys s) (e : Stable s t)
    (image : Installed c t)
    (f : Impact l v (stack u) .missing (byteView s.mem) (byteView t.mem)) :
    Frame c l v u ys t := by
  obtain ⟨eq,live⟩ := e
  have room := h.table.room
  exact ⟨h.toParsed.move (Transform.update h.toHeld eq (live.trans h.live) f) f (by decide),
    image,f.roots room (by decide) h.roots,
    f.vector (a := .extended) room (by decide) rfl h.values,f.reduced room (by decide) h.reduced⟩

theorem ListAt.same (h : ListAt c l v u ys i s) (e : Stable s t)
    (m : t.mem = s.mem) (len : t.regs.get .r8 = s.regs.get .r8) : ListAt c l v u ys i t := by
  have f : Impact l v (stack u) .missing (byteView s.mem) (byteView t.mem) :=
    ⟨fun q _ _ _ => by rw [m]⟩
  exact ⟨h.toFrame.step e (Blocks.sameImage h.image m) f,
    by rw [m]; exact h.stored,by rw [len,h.length]⟩

theorem Row.same (h : Row c l v u ys i s) (e : Keep s t) : Row c l v u ys i t :=
  ⟨h.toListAt.same e.1 e.2.1 e.2.2.2,by rw [e.2.2.1,h.ci]⟩

theorem Cursor.same (h : Cursor c l v u ys i j s) (e : Keep s t) (ix : t.regs.get .rcx = s.regs.get .rcx) :
    Cursor c l v u ys i j t := ⟨h.toRow.same e,by rw [ix,h.index]⟩

theorem Frame.limit (h : Frame c l v u ys s) :
    (Control.count s).toNat = v.indices.length := by
  have e : Rows.count s = Control.count s := by simp [Rows.count,Control.count]
  rw [← e,h.size,h.table.room.ready.lengths]

#print axioms Frame.step
#print axioms ListAt.same
#print axioms Row.same
#print axioms Cursor.same
#print axioms Frame.limit
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
