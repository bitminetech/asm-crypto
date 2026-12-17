import Proofs.KzgFk20.X86EndFrame
import Proofs.KzgFk20.X86CompressLoop
import Proofs.KzgFk20.X86RootsRun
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

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)

structure Images (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  one : One m w.source
  linear : LinearSetup rom w b m
  roots : w.RootsSetup b m
  fft : FftSetup rom w b m
  reversal : w.ReversalSetup b m
  compress : CompressSetup rom w b m

structure Resume (w : Session) (b : Bool) (st : TrustedSetup) (s : Cpu) : Prop where
  ready : w.Ready b s
  held : Held w.req w.frame s
  pc : s.rip = link w.base .extended
  input : w.req.Inputs st (view s)
  cells : Cells w.req (view s) (view s)

theorem Resume.begin (a : w.Resume b st s) :
    w.Parent b s (parentTrace shiftStart s) (execute shiftStart s) ∧
    w.LinearAt b st (view s) (execute shiftStart s) 0 := by
  obtain ⟨p,q,h⟩ := a.ready.shiftStart a.held a.pc
  refine ⟨p,q,⟨?_⟩,?_⟩
  · rw [h];exact fun _ _ _ => rfl
  · rw [h];exact ⟨fun _ _ => rfl,a.cells,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem Resume.pair (a : w.Resume b st s) (d : w.Resume b' st' t) :
    parentTrace shiftStart s = parentTrace shiftStart t ∧ (parentTrace shiftStart s).length ≤ 3 := by
  obtain ⟨eq,count⟩ := shiftStart_public (a.pc.trans d.pc.symm) (a.held.stack.trans d.held.stack.symm) a.held.live d.held.live
  exact ⟨eq,by rw [count] <;> decide⟩

inductive Walk (w : Session) (b : Bool) : Cpu → Events → Cpu → Prop where
  | nil (s) : Walk w b s [] s
  | main {s es t} (path : w.Parent b s es t) : Walk w b s es t
  | linear {s u t es fs e} (enter : w.IntoLinear b s u es e) (pass : w.LinearPass b u t fs e) :
      Walk w b s (es ++ fs) t
  | roots {s u t es fs} (enter : w.IntoRoots b s u es 128) (pass : w.RootsPass b u t fs) :
      Walk w b s (es ++ fs) t
  | fft {s u t es fs} (enter : w.IntoFft b s u es 128) (pass : w.FftPass b u t fs) :
      Walk w b s (es ++ fs) t
  | reversal {s u t es fs} (enter : w.IntoReversal b s u es 128) (pass : w.ReversalPass b u t fs) :
      Walk w b s (es ++ fs) t
  | compress {s u t es fs e} (enter : w.IntoCompress b s u es e) (pass : w.CompressPass b u t fs e) :
      Walk w b s (es ++ fs) t
  | append {s u t es fs} (p : Walk w b s es u) (q : Walk w b u fs t) : Walk w b s (es ++ fs) t

theorem LinearWalk.full (a : w.LinearWalk b s es t) : w.Walk b s es t := by
  induction a with
  | empty => exact .nil _
  | main p => exact .main p
  | child enter pass => exact .linear enter pass
  | append _ _ p q => exact .append p q

theorem CompressWalk.full (a : w.CompressWalk b s es t) : w.Walk b s es t := by
  induction a with
  | empty => exact .nil _
  | main p => exact .main p
  | child enter pass => exact .compress enter pass
  | append _ _ p q => exact .append p q

structure Body (w : Session) (b : Bool) (st : TrustedSetup) (s t : Cpu) (es : Events) : Prop where
  path : w.Walk b s es t
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.EncodingAt b st (view s) t 128

theorem Resume.finish {x y z q r : Cpu} {i j k l h : Events}
    (openPath : w.Parent b s es u) (same : view u = view s)
    (p : w.Prepared b st (view s) u x i)
    (a : w.RanRoots b st (view s) x y j)
    (d : w.RanFft b st (view s) y z k)
    (g : w.RanReversal b st (view s) z q l)
    (f : w.Encoded b st (view s) q r h 128) :
    w.Body b st s r (es ++ i ++ j ++ k ++ l ++ h) := by
  have first : Preserved w.req w.frame (view s) (view u) := by
    rw [same];exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨?_,(((((first.trans p.keep).trans a.keep).trans d.keep).trans g.keep).trans f.keep),f.done⟩
  obtain ⟨_,_,_,rfl,ia,oa⟩ := a.path
  obtain ⟨_,_,_,rfl,idle,od⟩ := d.path
  obtain ⟨_,_,_,_,_,rfl,ig,og,tail⟩ := g.path
  exact .append (.append (.append (.append (.append (.main openPath) p.path.full)
    (.roots ia oa)) (.fft idle od)) (.append (.reversal ig og) (.main tail))) f.path.full

def bodyBound := 3 + prefixBound + (7 + rootsBound) + fftBound + reverseBound + 128 * encodeCost

theorem Resume.body_pair (a : w.Resume b st s) (g : w.Resume b' st' t)
    (left : Images rom w b (view s)) (right : Images rom w b' (view t))
    (same : w.req.coefficients (view s) = w.req.coefficients (view t)) :
    ∃ x y es, w.Body b st s x es ∧ w.Body b' st' t y es ∧ es.length ≤ bodyBound := by
  obtain ⟨eq,nb⟩ := a.pair g
  obtain ⟨p,x⟩ := a.begin
  obtain ⟨q,y⟩ := g.begin
  rw [← eq] at q
  obtain ⟨_,_,_,pl,pr,nl⟩ := x.prepare_pair y left.linear right.linear a.input g.input same left.one right.one
  obtain ⟨_,_,_,rl,rr,nr⟩ := pl.done.run_pair pr.done left.roots right.roots
  obtain ⟨_,_,_,fl,fr,nf⟩ := rl.done.run_pair rr.done left.fft right.fft
  obtain ⟨_,_,_,vl,vr,nv⟩ := fl.done.run_pair fr.done left.reversal right.reversal
  obtain ⟨_,_,_,cl,cr,nc⟩ := vl.done.all_pair vr.done left.compress right.compress 128 rfl
  refine ⟨_,_,_,finish p (a.ready.shiftStart a.held a.pc).2.2 pl rl fl vl cl,
    finish q (g.ready.shiftStart g.held g.pc).2.2 pr rr fr vr cr,?_⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add nb nl) nr) nf) nv) nc

#print axioms Resume.body_pair

end Session

end Crypto.Kzg.Fk20.X86_64
