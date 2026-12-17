import Proofs.KzgG1Lincomb.X86Session
import Proofs.KzgG1Lincomb.X86CopyTrace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.G1Fft (wordAt word_valid word_aligned wordAt_branch transferWord Copied)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.X86_64 (byteView_write64 byteView_read64)

inductive Mode where
  | init | clear | bucket

def Mode.source (s : Cpu) : Mode → Address
  | .init => s.regs.get .r11
  | .clear => s.regs.get .r11
  | .bucket => s.regs.get .r14

def Mode.target (s : Cpu) : Mode → Address
  | .init => s.regs.get .rbx
  | .clear => s.regs.get .rdi
  | .bucket => s.regs.get .rdi

def Mode.ops : Mode → List Instr
  | .init => initWord
  | .clear => clearWord
  | .bucket => bucketWord

theorem CopyKept.join {u : Cpu} (a : CopyKept s t) (b : CopyKept t u) : CopyKept s u :=
  ⟨b.1,
    b.2.1.trans a.2.1,
    b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1,
    b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2⟩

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
  checked : checkFragment w.adx off kind.ops = true
  fit : off < 642

structure Moving (w : Session) (j : Job w) (b : Bool) (start s : Cpu) (i : Nat) : Prop where
  active : w.Active b s
  pc : s.rip = if i < 18 then w.base + word j.off else w.base + word j.off + 21#64
  live : Live s
  stack : s.regs.get .rsp = w.frame.low
  src : j.kind.source s = j.src.base
  dst : j.kind.target s = j.dst.base
  count : s.regs.get .r9 = word (8 * i)
  keep : CopyKept start s
  access : ∀ p, j.src.Contains p → canonical p = true ∧ (w.auth b).readable p

variable {j : Job w} {u v : Cpu}
theorem Moving.allowed (h : w.Moving j b u s i) (hi : i < 18) :
    MayRead (w.auth b) (j.kind.source s + s.regs.get .r9) ∧
    MayWrite (w.auth b) (j.kind.target s + s.regs.get .r9) := by
  rw [h.src,h.dst,h.count]
  have z := j.dest
  constructor
  · obtain ⟨a,inside⟩ := word_valid j.valid j.width hi
    rintro _ ⟨k,hk,rfl⟩
    exact h.access _ (inside _ (caller_region_contains_offset _ a k hk))
  · obtain ⟨a,inside⟩ := word_valid z.valid z.width hi
    rintro _ ⟨k,hk,rfl⟩
    exact h.active.ready.write _ (z.writable _ (inside _ (caller_region_contains_offset _ a k hk)))

theorem Moving.public (h : w.Moving j b u s i) (k : w.Moving j b' v t i) (hi : i < 18) :
    parentTrace j.kind.ops s = parentTrace j.kind.ops t ∧ (parentTrace j.kind.ops s).length ≤ 7 := by
  have pc := h.pc.trans k.pc.symm
  have a := h.src.trans k.src.symm
  have z := h.dst.trans k.dst.symm
  have n := h.count.trans k.count.symm
  cases e : j.kind
  · rw [e] at a z
    have eq := initWord_public pc (h.stack.trans k.stack.symm) h.live k.live a n z
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩
  · rw [e] at a z
    have eq := clearWord_public pc (h.stack.trans k.stack.symm) h.live k.live a n z
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩
  · rw [e] at a z
    have eq := bucketWord_public pc (h.stack.trans k.stack.symm) h.live k.live a n z
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩

theorem Moving.advance (h : w.Moving j b u s i) (hi : i < 18) :
    w.Parent b s (parentTrace j.kind.ops s) (execute j.kind.ops s) ∧
    w.Moving j b u (execute j.kind.ops s) (i+1) ∧
    view (execute j.kind.ops s) = transferWord j.src j.dst (view s) i := by
  have a := h.active.ready
  have site := h.pc.trans (if_pos hi)
  have g := h.allowed hi
  have can : canonical s.rip = true := by rw [site]; exact a.canonicalAt j.fit
  have grant : Crypto.Poly1305.X86_64.DataGrants (w.auth b) j.kind.ops s := by
    cases e : j.kind <;> rw [e] at g
    · exact initWord_grants h.live g.1 g.2
    · exact clearWord_grants h.live g.1 g.2
    · exact bucketWord_grants h.live g.1 g.2
  have result :
    let t := execute j.kind.ops s
    CopyKept s t ∧
    t.mem = s.mem.writeSize .q (j.kind.target s + s.regs.get .r9) (s.mem.readSize .q (j.kind.source s + s.regs.get .r9)) ∧
    j.kind.target t = j.kind.target s ∧ t.regs.get .r9 = s.regs.get .r9 + 8#64 ∧
    j.kind.source t = j.kind.source s ∧
    t.rip = (if s.regs.get .r9 + 8#64 < 144#64 then s.rip else s.rip + 21#64) := by
    cases e : j.kind
    · exact initWord_effect s h.live can
    · exact clearWord_effect s h.live can
    · exact bucketWord_effect s h.live can
  obtain ⟨k,mem,dst,count,src,pc⟩ := result
  have path := a.path j.checked site grant k.1
  have moved : view (execute j.kind.ops s) = transferWord j.src j.dst (view s) i := by
    rw [view,mem,byteView_write64,byteView_read64,h.src,h.dst,h.count];rfl
  have active := h.active.step (a.keep path) (.copy w.layout.toLayout j.dest hi moved
    (local_perm (w := w) (b := b) path))
  refine ⟨path,⟨active,?_,k.1,k.2.1.trans h.stack,src.trans h.src,dst.trans h.dst,?_,
    h.keep.join k,?_⟩,moved⟩
  · rw [pc,site,h.count]
    simp only [word,wordAt_branch i hi]
  · rw [count,h.count,Nat.mul_succ,word,word,BitVec.ofNat_add]
  · exact h.access

def series (j : Job w) (start : States) : Transfer States (Crypto.X86_64.Event) where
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
    refine ⟨fun b => execute j.kind.ops (s b),parentTrace j.kind.ops (s false),?_,same.2,
      fun b => (next b).2.1,fun b => (next b).2.2⟩
    intro b
    cases b
    · exact (next false).1
    · rw [same.1];exact (next true).1

#print axioms series
end Session
end Crypto.Kzg.G1Lincomb.X86_64
