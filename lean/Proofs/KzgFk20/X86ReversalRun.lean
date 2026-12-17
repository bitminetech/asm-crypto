import Proofs.KzgFk20.X86ReversalPass
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (Invocation codeRegion inputRegion)
open Crypto.KzgBitReversal.X86_64 (stackRegion scratchRegion)
open Crypto.Kzg.BatchInverse (Scratch)

structure ReversalSetup (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  target : Targets w
  image : ∀ u : Cpu, u.rip = w.reverseBase → u.regs.get .rsp = w.frame.low - 8#64 →
    w.StableAt m u → w.ReversalImage b u

structure EncodingAt (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s : Cpu) (e : Nat) : Prop where
  here : w.At b s (if e < 128 then 450 else 490) e
  stable : w.StableAt m s
  data : ∃ k, Encoding w.req st m k (view s) e

structure ToReversal (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : Cpu) (es : Events) : Prop where
  launch : w.IntoReversal b s u es 128
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Transformed w.req st m (view u)
  image : w.ReversalImage b u

theorem AtReversal.enter (a : w.AtReversal b st m s) (setup : w.ReversalSetup b m) :
    w.ToReversal b st m s (w.reversalEntry s) (w.reversalEvents s) := by
  have go := a.here.enter_reversal setup.target
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  have fixed := a.stable.parent go.path keep
  exact ⟨go,fixed,keep,a.data.move w.layout.valid still,setup.image _ go.pc go.stack fixed⟩

structure RanReversal (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : Cpu) (es : Events) : Prop where
  path : ∃ u v front mid tail, es = front ++ mid ++ tail ∧ w.IntoReversal b s u front 128 ∧
    w.ReversalPass b u v mid ∧ w.Parent b v tail t
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.EncodingAt b st m t 0

theorem ToReversal.after (a : w.ToReversal b st m s u es) (p : w.ReversalPass b u t fs) :
    w.At b t 447 128 := a.launch.back p.ret (p.ready a.launch.ready).1

theorem ToReversal.finish (a : w.ToReversal b st m s u es) (p : w.ReversalPass b u t fs) :
    w.RanReversal b st m s (execute proofStart t) (es ++ fs ++ parentTrace proofStart t) := by
  have here := a.after p
  have keep := p.frame.keep w.layout (fun q hq => .inl (w.layout.valid.points_inside q hq))
  have stable : w.StableAt m t := ⟨fun q h k => (keep.frame q h k).trans (a.stable.frame q h k)⟩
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
  have tail := proofStart_public (i.pcEq j) (i.spEq j) i.mark.live j.mark.live
  refine ⟨_,execute proofStart y,_,l.finish p,?_,?_⟩
  · rw [tail.1];exact r.finish q
  · rw [List.length_append,List.length_append,count,tail.2]
    exact Nat.add_le_add (Nat.add_le_add (by decide) bound) (Nat.le_refl _)

#print axioms AtReversal.run_pair

end Session

end Crypto.Kzg.Fk20.X86_64
