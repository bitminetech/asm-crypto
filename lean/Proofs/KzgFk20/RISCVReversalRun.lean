import Proofs.KzgFk20.RISCVReversalPass
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.RISCV64 (Invocation codeRegion inputRegion)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)

structure ReversalSetup (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  image : ∀ u : CPU, u.pc = w.reverseBase → u.reg 2#5 = w.frame.low →
    w.StableAt m u → w.ReversalImage b u

structure EncodingAt (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s : CPU) (e : Nat) : Prop where
  here : w.At b s (if e < 128 then 342 else 376) e
  stable : w.StableAt m s
  data : ∃ k, Encoding w.req st m k (view s) e

structure ToReversal (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : CPU) (es : Events) : Prop where
  launch : w.IntoReversal b s u es 128
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Transformed w.req st m (view u)
  image : w.ReversalImage b u

theorem AtReversal.enter (a : w.AtReversal b st m s) (setup : w.ReversalSetup b m) :
    w.ToReversal b st m s (w.reversalEntry s) (w.reversalEvents s) := by
  have go := a.here.enter_reversal
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  have fixed := a.stable.parent go.path keep
  exact ⟨go,fixed,keep,a.data.move w.layout.valid still,setup.image _ go.pc go.stack fixed⟩

structure RanReversal (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : CPU) (es : Events) : Prop where
  path : ∃ u v front mid tail, es = front ++ mid ++ tail ∧ w.IntoReversal b s u front 128 ∧
    w.ReversalPass b u v mid ∧ w.Parent b v tail t
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.EncodingAt b st m t 0

theorem ToReversal.after (a : w.ToReversal b st m s u es) (p : w.ReversalPass b u t fs) :
    w.At b t 340 128 := a.launch.back p.ret (p.ready a.launch.ready).1

theorem ToReversal.finish (a : w.ToReversal b st m s u es) (p : w.ReversalPass b u t fs) :
    w.RanReversal b st m s (execute proofStart t) (es ++ fs ++ observations proofStart t) := by
  have here := a.after p
  have keep := p.frame.keep w.layout (fun q hq => .inl (w.layout.valid.points_inside q hq))
  have stable : w.StableAt m t := ⟨fun q h k => (keep.frame q h k).trans (a.stable.frame q h k), fun q => ((p.ready a.launch.ready).2 q).trans (a.stable.perm q)⟩
  have data := a.data.encode w.layout.valid (p.frame.keeps w.layout) p.rev
  obtain ⟨path,out,mem⟩ := here.ready.proofStart here.mark.toWorking here.mark.pc
  exact ⟨⟨u,t,es,fs,_,rfl,a.launch,p,path⟩,(a.keep.trans keep).trans (.same mem),
    out,stable.parent path (.same mem),view t,by rw [mem];exact data⟩

def reverseBound := 6 + reversalCost + 1

theorem AtReversal.run_pair (a : w.AtReversal b st m s) (g : w.AtReversal b' st' n t)
    (left : w.ReversalSetup b m) (right : w.ReversalSetup b' n) :
    ∃ x y es, w.RanReversal b st m s x es ∧ w.RanReversal b' st' n t y es ∧ es.length ≤ reverseBound := by
  have l := a.enter left
  have r := g.enter right
  obtain ⟨events,count⟩ := a.here.enter_reversal_pair g.here
  rw [←events] at r
  obtain ⟨x,y,fs,p,q,bound⟩ := reversal_pair l.launch r.launch l.image r.image
  have i := l.after p
  have j := r.after q
  have tail := proofStart_public (i.pcEq j)
  refine ⟨_,execute proofStart y,_,l.finish p,?_,?_⟩
  · rw [tail.1];exact r.finish q
  · rw [List.length_append,List.length_append,count,tail.2]
    exact Nat.add_le_add (Nat.add_le_add (by decide) bound) (Nat.le_refl _)

#print axioms AtReversal.run_pair

end Session

end Crypto.Kzg.Fk20.RISCV64
