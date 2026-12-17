import Proofs.KzgG1Lincomb.RISCVSession
import Proofs.KzgG1Lincomb.RISCVCopyTrace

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

open Crypto.Kzg.G1Fft (wordAt word_valid word_aligned wordAt_branch transferWord Copied)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

inductive Mode where
  | init | clear | bucket

def Mode.source (s : CPU) : Mode → Address
  | .init => s.reg 28#5
  | .clear => s.reg 28#5
  | .bucket => s.reg 21#5

def Mode.target (s : CPU) : Mode → Address
  | .init => s.reg 9#5
  | .clear => s.reg 29#5
  | .bucket => s.reg 24#5

def Mode.ops : Mode → List Crypto.X25519.Invert.RISCV64.Op
  | .init => initWord
  | .clear => clearWord
  | .bucket => bucketWord

theorem CopyKept.join {u : CPU} (a : CopyKept s t) (b : CopyKept t u) : CopyKept s u :=
  ⟨b.1.trans a.1,
    b.2.1.trans a.2.1,
    b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,
    b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2.2.2.2⟩

namespace Session
variable {w : Session} {b b' : Bool} {i : Nat}

structure Job (w : Session) where
  kind : Mode
  off : Nat
  src : Region
  dst : Region
  valid : src.Valid
  width : src.bytes = 144
  aligned : src.base.toNat % 8 = 0
  dest : Dest w.req w.frame dst 144
  apart : src.Disjoint dst
  checked : Crypto.RISCV64.Linked.checkFragment referenceImages () off kind.ops = true

structure Moving (w : Session) (j : Job w) (b : Bool) (start s : CPU) (i : Nat) : Prop where
  active : w.Active b s
  pc : s.pc = if i < 18 then w.base + word j.off else w.base + word j.off + 26#64
  live : Live s
  stack : s.reg 2#5 = w.frame.low
  src : j.kind.source s = j.src.base
  dst : j.kind.target s = j.dst.base
  count : s.reg 5#5 = word (8 * i)
  keep : CopyKept start s
  access : ∀ p, j.src.Contains p → s.mem.canRead p 1 = true

variable {j : Job w} {u v : CPU}
theorem Moving.allowed (h : w.Moving j b u s i) (hi : i < 18) :
    s.mem.canRead (j.kind.source s + s.reg 5#5) 8 = true ∧
    s.mem.canWrite (j.kind.target s + s.reg 5#5) 8 = true := by
  rw [h.src,h.dst,h.count]
  have z := j.dest
  constructor
  · exact caller_region_read _ _ j.valid h.access (8 * i) 8 (by rw [j.width];omega)
  · exact caller_region_write _ _ z.valid (fun p hp => h.active.ready.write p (z.writable p hp))
      (8 * i) 8 (by rw [z.width];omega)

theorem Moving.public (h : w.Moving j b u s i) (k : w.Moving j b' v t i) (hi : i < 18) :
    observations j.kind.ops s = observations j.kind.ops t ∧ (observations j.kind.ops s).length ≤ 7 := by
  have pc := h.pc.trans k.pc.symm
  have a := h.src.trans k.src.symm
  have z := h.dst.trans k.dst.symm
  have n := h.count.trans k.count.symm
  cases e : j.kind
  · rw [e] at a z
    have eq := initWord_public pc a n z
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩
  · rw [e] at a z
    have eq := clearWord_public pc a n z
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩
  · rw [e] at a z
    have eq := bucketWord_public pc a n z
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩

theorem Moving.advance (h : w.Moving j b u s i) (hi : i < 18) :
    w.Parent b s (observations j.kind.ops s) (execute j.kind.ops s) ∧
    w.Moving j b u (execute j.kind.ops s) (i+1) ∧
    view (execute j.kind.ops s) = transferWord j.src j.dst (view s) i := by
  have a := h.active.ready
  have site := h.pc.trans (if_pos hi)
  have g := h.allowed hi
  have ra : (j.kind.source s + s.reg 5#5).toNat % 8 = 0 := by
    rw [h.src,h.count]; exact word_aligned j.aligned i
  have wa : (j.kind.target s + s.reg 5#5).toNat % 8 = 0 := by
    rw [h.dst,h.count]; exact word_aligned j.dest.aligned i
  have grant : Crypto.X25519.Invert.RISCV64.DataGrants j.kind.ops s := by
    cases e : j.kind <;> rw [e] at g ra wa
    · exact initWord_grants g.1 ra g.2 wa
    · exact clearWord_grants g.1 ra g.2 wa
    · exact bucketWord_grants g.1 ra g.2 wa
  have result :
    let t := execute j.kind.ops s
    CopyKept s t ∧
    t.mem = s.mem.write64 (j.kind.target s + s.reg 5#5) (s.mem.read64 (j.kind.source s + s.reg 5#5)) ∧
    j.kind.target t = j.kind.target s ∧ t.reg 5#5 = s.reg 5#5 + 8#64 ∧
    j.kind.source t = j.kind.source s ∧
    t.pc = (if s.reg 5#5 + 8#64 < 144#64 then s.pc else s.pc + 26#64) := by
    cases e : j.kind
    · exact initWord_effect s
    · exact clearWord_effect s
    · exact bucketWord_effect s
  obtain ⟨k,mem,dst,count,src,pc⟩ := result
  have path := a.path j.checked site grant
  have moved : view (execute j.kind.ops s) = transferWord j.src j.dst (view s) i := by
    rw [view,mem,h.src,h.dst,h.count];rfl
  have active := h.active.step (a.keep path) (.copy w.layout.toLayout j.dest hi moved
    (local_perm (w := w) (b := b) path))
  refine ⟨path,⟨active,?_,trivial,k.1.trans h.stack,src.trans h.src,dst.trans h.dst,?_,
    h.keep.join k,?_⟩,moved⟩
  · rw [pc,site,h.count]
    simp only [word,wordAt_branch i hi]
  · rw [count,h.count,Nat.mul_succ,word,word,BitVec.ofNat_add]
  · intro p hp
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.access p hp)

def series (j : Job w) (start : States) : Transfer States (List Access) where
  src := j.src
  dst := j.dst
  memory s b := view (s b)
  atWord s n := ∀ b, w.Moving j b (start b) (s b) n
  path s es t := ∀ b, w.Parent b (s b) es (t b)
  append a z b := (a b).append (z b)
  step := by
    intro i s hi h
    have same := (h false).public (h true) hi
    have next (b : Bool) := (h b).advance hi
    refine ⟨fun b => execute j.kind.ops (s b),observations j.kind.ops (s false),?_,same.2,
      fun b => (next b).2.1,fun b => (next b).2.2⟩
    intro b
    cases b
    · exact (next false).1
    · rw [same.1];exact (next true).1

#print axioms series
end Session
end Crypto.Kzg.G1Lincomb.RISCV64
