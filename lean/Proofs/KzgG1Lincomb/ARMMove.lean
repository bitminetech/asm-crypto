import Proofs.KzgG1Lincomb.ARMSession
import Proofs.KzgG1Lincomb.ARMCopyTrace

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

open Crypto.Kzg.G1Fft (wordAt word_valid word_aligned wordAt_branch transferWord Copied)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

inductive Mode where
  | init | clear | bucket

def Mode.source (s : State) : Mode → Address
  | .init => s.readReg64 .x11
  | .clear => s.readReg64 .x11
  | .bucket => s.readReg64 .x23

def Mode.target (s : State) : Mode → Address
  | .init => s.readReg64 .x19
  | .clear => s.readReg64 .x13
  | .bucket => s.readReg64 .x26

def Mode.ops : Mode → List Arm64.Instr
  | .init => initWord
  | .clear => clearWord
  | .bucket => bucketWord

theorem CopyKept.join {u : State} (a : CopyKept s t) (b : CopyKept t u) : CopyKept s u :=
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
    b.2.2.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.2.2.2.1,
    b.2.2.2.2.2.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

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
  checked : Crypto.Poly1305.ARM64.checkStraightLine wrapper off kind.ops = true

structure Moving (w : Session) (j : Job w) (b : Bool) (start s : State) (i : Nat) : Prop where
  active : w.Active b s
  pc : s.pc = if i < 18 then w.base + word j.off else w.base + word j.off + 20#64
  live : Live s
  stack : s.sp = w.frame.low
  src : j.kind.source s = j.src.base
  dst : j.kind.target s = j.dst.base
  count : s.readReg64 .x9 = word (8 * i)
  keep : CopyKept start s
  access : ∀ p, j.src.Contains p → s.mem.canRead p 1 = true

variable {j : Job w} {u v : State}
theorem Moving.allowed (h : w.Moving j b u s i) (hi : i < 18) :
    s.mem.canRead (j.kind.source s + s.readReg64 .x9) 8 = true ∧
    s.mem.canWrite (j.kind.target s + s.readReg64 .x9) 8 = true := by
  rw [h.src,h.dst,h.count]
  have z := j.dest
  constructor
  · exact caller_region_read _ _ j.valid h.access (8 * i) 8 (by rw [j.width];omega)
  · exact caller_region_write _ _ z.valid (fun p hp => h.active.ready.write p (z.writable p hp))
      (8 * i) 8 (by rw [z.width];omega)

theorem Moving.public (h : w.Moving j b u s i) (k : w.Moving j b' v t i) (hi : i < 18) :
    decodedEvents j.kind.ops s = decodedEvents j.kind.ops t ∧ (decodedEvents j.kind.ops s).length ≤ 7 := by
  have pc := h.pc.trans k.pc.symm
  have a := h.src.trans k.src.symm
  have z := h.dst.trans k.dst.symm
  have n := h.count.trans k.count.symm
  have r := h.allowed hi
  have g := k.allowed hi
  cases e : j.kind
  · rw [e] at a z r g
    have eq := initWord_public pc (h.stack.trans k.stack.symm) a n z r.1 r.2 g.1 g.2
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩
  · rw [e] at a z r g
    have eq := clearWord_public pc (h.stack.trans k.stack.symm) a n z r.1 r.2 g.1 g.2
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩
  · rw [e] at a z r g
    have eq := bucketWord_public pc (h.stack.trans k.stack.symm) a n z r.1 r.2 g.1 g.2
    exact ⟨eq.1,by rw [Mode.ops,eq.2] <;> decide⟩

theorem Moving.advance (h : w.Moving j b u s i) (hi : i < 18) :
    w.Parent b s (decodedEvents j.kind.ops s) (runDecoded j.kind.ops s) ∧
    w.Moving j b u (runDecoded j.kind.ops s) (i+1) ∧
    view (runDecoded j.kind.ops s) = transferWord j.src j.dst (view s) i := by
  have a := h.active.ready
  have site := h.pc.trans (if_pos hi)
  have g := h.allowed hi
  have result :
    let t := runDecoded j.kind.ops s
    CopyKept s t ∧
    t.mem = s.mem.write64 (j.kind.target s + s.readReg64 .x9) (s.mem.read64 (j.kind.source s + s.readReg64 .x9)) ∧
    j.kind.source t = j.kind.source s ∧ t.readReg64 .x9 = s.readReg64 .x9 + 8#64 ∧
    j.kind.target t = j.kind.target s ∧
    t.pc = (if s.readReg64 .x9 + 8#64 < 144#64 then s.pc else s.pc + 20#64) := by
    cases e : j.kind <;> rw [e] at g
    · exact initWord_effect s g.1 g.2
    · exact clearWord_effect s g.1 g.2
    · exact bucketWord_effect s g.1 g.2
  obtain ⟨k,mem,src,count,dst,pc⟩ := result
  have path := a.path j.checked site (k.1.trans h.live)
  have moved : view (runDecoded j.kind.ops s) = transferWord j.src j.dst (view s) i := by
    rw [view,mem,h.src,h.dst,h.count];rfl
  have active := h.active.step (a.keep path) (.copy w.layout.toLayout j.dest hi moved
    (local_perm (w := w) (b := b) path))
  refine ⟨path,⟨active,?_,k.1.trans h.live,k.2.1.trans h.stack,src.trans h.src,dst.trans h.dst,?_,
    h.keep.join k,?_⟩,moved⟩
  · rw [pc,site,h.count]
    simp only [word,wordAt_branch i hi]
  · rw [count,h.count,Nat.mul_succ,word,word,BitVec.ofNat_add]
  · exact fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.access p hp)

def series (j : Job w) (start : States) : Transfer States (InstructionObservation) where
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
    refine ⟨fun b => runDecoded j.kind.ops (s b),decodedEvents j.kind.ops (s false),?_,same.2,
      fun b => (next b).2.1,fun b => (next b).2.2⟩
    intro b
    cases b
    · exact (next false).1
    · rw [same.1];exact (next true).1

#print axioms series
end Session
end Crypto.Kzg.G1Lincomb.ARM64
