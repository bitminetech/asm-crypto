import Proofs.KzgFk20.Stages
import Proofs.KzgFk20.X86FftPass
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
structure FftSetup (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 2288 ≤ w.frame.child
  target : Targets w
  back : canonical (link w.base .fft) = true
  image : ∀ u : Cpu, u.rip = receiver w.adx w.base .fft → u.regs.get .rsp = w.frame.low - 8#64 →
    G1Fft.X86_64.request u 7 = w.req.fft w.count →
    w.StableAt m u → FftImage rom w b u
  count : Literal w.req w.frame w.count
  value : m.read64 w.count = 128#64
  read : ∀ p, (Region.mk w.count 8).Contains p → canonical p = true ∧ (w.auth b).readable p

structure AtFft (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : Cpu) : Prop where
  here : w.At b s 392 128
  stable : w.StableAt m s
  data : Tabled w.req st m (view s)

structure AtReversal (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : Cpu) : Prop where
  here : w.At b s 420 128
  stable : w.StableAt m s
  data : Transformed w.req st m (view s)

structure ToFft (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : Cpu) (es : Events) : Prop where
  launch : w.IntoFft b s u es 128
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Tabled w.req st m (view u)
  child : G1Fft.X86_64.Admission rom (fftCtx w b u)

theorem AtFft.enter (a : w.AtFft b st m s) (setup : FftSetup rom w b m) :
    ToFft rom w b st m s (w.fftEntry s) (w.fftEvents s) := by
  have go := a.here.enter_fft setup.target
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  have fixed := a.stable.parent go.path keep
  have data := a.data.move w.layout.valid still
  have image := setup.image _ go.pc go.stack go.request fixed
  have count := (setup.count.stable fixed.frame).trans setup.value
  exact ⟨go,fixed,keep,data,go.admit_fft setup.count setup.read setup.room image setup.back (data.inputs count)⟩

structure RanFft (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : Cpu) (es : Events) : Prop where
  path : ∃ u front tail, es = front ++ tail ∧ w.IntoFft b s u front 128 ∧ w.FftPass b u t tail
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.AtReversal b st m t

theorem ToFft.finish (a : ToFft rom w b st m s u es) (p : w.FftPass b u t fs) :
    w.RanFft b st m s t (es ++ fs) := by
  have keep := p.frame.keep w.layout (fun q hq => .inl (w.layout.valid.points_inside q hq))
  exact ⟨⟨u,es,fs,rfl,a.launch,p⟩,a.keep.trans keep,
    a.launch.back p.ret (p.ready a.launch.ready),a.stable.fft p keep,
    a.data.fft w.layout.valid (p.frame.keeps w.layout) p.result⟩

def fftBound := 7 + G1Fft.X86_64.instructionBound 7

theorem AtFft.run_pair (a : w.AtFft b st m s) (g : w.AtFft b' st' n t)
    (left : FftSetup rom w b m) (right : FftSetup rom w b' n) :
    ∃ x y es, w.RanFft b st m s x es ∧ w.RanFft b' st' n t y es ∧ es.length ≤ fftBound := by
  have l := a.enter left
  have r := g.enter right
  obtain ⟨events,count⟩ := a.here.enter_fft_pair g.here
  rw [←events] at r
  obtain ⟨x,y,fs,p,q,bound⟩ := fft_pair l.launch r.launch left.room l.child r.child
  refine ⟨x,y,_,l.finish p,r.finish q,?_⟩
  rw [List.length_append,count]
  exact Nat.add_le_add (by decide) bound

#print axioms AtFft.run_pair

end Session

end Crypto.Kzg.Fk20.X86_64
