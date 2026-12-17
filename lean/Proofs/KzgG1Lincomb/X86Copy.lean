import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Model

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


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


theorem Shared.locals_preserved (z : w.Shared) (h : w.Core b s) (g : w.Core b t)
    (mem : ∀ p, w.frame.workspace.Contains p → (view t).cells p = (view s).cells p)
    (hi : i+8 ≤ 24) :
    t.mem.readSize .q (t.regs.get .rsp + word i) = s.mem.readSize .q (s.regs.get .rsp + word i) := by
  have he := local_same (t := view t) (m := view s) w.layout.good z.locals hi
    (fun p hp => mem p (local_inside w.layout.good z.locals hi p hp))
  rw [h.stack,g.stack]
  simpa only [view,word,Crypto.X86_64.byteView_read64] using he

structure Begin (w : Session) (job : Job w) (b : Bool) (s : Cpu) : Prop extends w.Here b s job.off where
  src : job.kind.source s = job.src.base
  dst : job.kind.target s = job.dst.base
  count0 : s.regs.get .r9 = 0#64
  access : ∀ p, job.src.Contains p → canonical p = true ∧ (w.auth b).readable p

structure After (w : Session) (job : Job w) (b : Bool) (s t : Cpu) : Prop
    extends w.Here b t (job.off + 21) where
  copied : Copied job.src job.dst (view s) (view t)
  cursor : counter t = counter s
  win : window t = window s
  scalars : factorBase t = factorBase s
  run : running w.req s → running w.req t
  source : job.kind.source t = job.src.base

variable {job : Job w}
theorem Begin.first (h : w.Begin job b s) : w.Moving job b s s 0 :=
  ⟨h.active,h.pc,h.live,h.stack,h.src,h.dst,h.count0,⟨h.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.access⟩

theorem Moving.last (z : w.Shared) (beg : w.Begin job b s)
    (h : w.Moving job b s t 18) (cp : Copied job.src job.dst (view s) (view t))
    (sep : job.dst.Disjoint w.frame.area) : w.After job b s t := by
  have core : w.Core b t := ⟨h.active,h.live,h.stack,
    h.keep.2.2.1.trans beg.result,
    h.keep.2.2.2.1.trans beg.points,
    h.keep.2.2.2.2.1.trans beg.count,
    h.keep.2.2.2.2.2.1.trans beg.buf,
    h.keep.2.2.2.2.2.2.1.trans beg.temp⟩
  have mem : ∀ p, w.frame.workspace.Contains p → (view t).cells p = (view s).cells p :=
    fun p hp => cp.frame p (fun hit => sep p ⟨hit,w.layout.good.inside _ _ w.layout.good.workspace_fits p hp⟩)
  have keep {i : Nat} (hi : i+8 ≤ 24) := z.locals_preserved beg.toCore core mem hi
  refine ⟨⟨core,?_⟩,cp,h.keep.2.2.2.2.2.2.2,keep (i := 8) (by decide),?_,fun _ => trivial,h.src⟩
  · rw [word,BitVec.ofNat_add,← BitVec.add_assoc];exact h.pc
  · simpa [word,factorBase] using keep (i := 0) (by decide)

theorem Family.transfer (a : Family w) (z : w.Shared) (job : Job w)
    (start : ∀ b, w.Begin job b (S b)) (sep : job.dst.Disjoint w.frame.area) :
    ∃ T, a.Travel S T 126 ∧ ∀ b, w.After job b (S b) (T b) := by
  obtain ⟨T,e,path,le,last,mem⟩ := (series job S).complete (s := S) (fun b => (start b).first)
    job.valid job.dest.valid job.width job.dest.width job.apart
  exact ⟨T,⟨e,fun b => a.embed (path b),le⟩,fun b =>
    Moving.last z (start b) (last b) (mem b) sep⟩

#print axioms Family.transfer
end Session
end Crypto.Kzg.G1Lincomb.X86_64
