import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.ARMModel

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


structure Begin (w : Session) (job : Job w) (b : Bool) (s : State) : Prop extends w.Here b s job.off where
  src : job.kind.source s = job.src.base
  dst : job.kind.target s = job.dst.base
  count0 : s.readReg64 .x9 = 0#64
  access : ∀ p, job.src.Contains p → s.mem.canRead p 1 = true

structure After (w : Session) (job : Job w) (b : Bool) (s t : State) : Prop
    extends w.Here b t (job.off + 20) where
  copied : Copied job.src job.dst (view s) (view t)
  cursor : counter t = counter s
  win : window t = window s
  scalars : factorBase t = factorBase s
  run : running w.req s → running w.req t
  source : job.kind.source t = job.src.base

variable {job : Job w}
theorem Begin.first (h : w.Begin job b s) : w.Moving job b s s 0 :=
  ⟨h.active,h.pc,h.live,h.stack,h.src,h.dst,h.count0,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.access⟩

theorem Moving.last (z : w.Shared) (beg : w.Begin job b s)
    (h : w.Moving job b s t 18) (cp : Copied job.src job.dst (view s) (view t))
    (sep : job.dst.Disjoint w.frame.area) : w.After job b s t := by
  have core : w.Core b t := ⟨h.active,h.live,h.stack,
    h.keep.2.2.1.trans beg.result,
    h.keep.2.2.2.1.trans beg.points,
    h.keep.2.2.2.2.1.trans beg.count,
    h.keep.2.2.2.2.2.1.trans beg.buf,
    h.keep.2.2.2.2.2.2.1.trans beg.temp⟩
  refine ⟨⟨core,?_⟩,cp,h.keep.2.2.2.2.2.2.2.1,h.keep.2.2.2.2.2.2.2.2.1,h.keep.2.2.2.2.2.2.2.2.2.2.1,fun eq => h.keep.2.2.2.2.2.2.2.2.2.2.1.trans eq,h.src⟩
  · rw [word,BitVec.ofNat_add,← BitVec.add_assoc];exact h.pc

theorem Family.transfer (a : Family w) (z : w.Shared) (job : Job w)
    (start : ∀ b, w.Begin job b (S b)) (sep : job.dst.Disjoint w.frame.area) :
    ∃ T, a.Travel S T 126 ∧ ∀ b, w.After job b (S b) (T b) := by
  obtain ⟨T,e,path,le,last,mem⟩ := (series job S).complete (s := S) (fun b => (start b).first)
    job.valid job.dest.valid job.width job.dest.width job.apart
  exact ⟨T,⟨e,fun b => a.embed (path b),le⟩,fun b =>
    Moving.last z (start b) (last b) (mem b) sep⟩

#print axioms Family.transfer
end Session
end Crypto.Kzg.G1Lincomb.ARM64
