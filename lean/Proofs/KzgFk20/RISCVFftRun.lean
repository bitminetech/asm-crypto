import Proofs.KzgFk20.Stages
import Proofs.KzgFk20.RISCVFftPass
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
structure FftSetup (rom : Region → Prop) (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 2480 ≤ w.frame.child
  back : link w.base .fft &&& ~~~(1#64) = link w.base .fft
  image : ∀ u : CPU, u.pc = receiver w.base .fft → u.reg 2#5 = w.frame.low →
    G1Fft.RISCV64.request u 7 = w.req.fft w.count →
    w.StableAt m u → FftImage rom w b u
  count : Literal w.req w.frame w.count
  value : m.read64 w.count = 128#64
  read : ∀ u : CPU, w.StableAt m u → ∀ p, (Region.mk w.count 8).Contains p → u.mem.canRead p 1 = true

structure AtFft (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : CPU) : Prop where
  here : w.At b s 292 128
  stable : w.StableAt m s
  data : Tabled w.req st m (view s)

structure AtReversal (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory) (s : CPU) : Prop where
  here : w.At b s 318 128
  stable : w.StableAt m s
  data : Transformed w.req st m (view s)

structure ToFft (rom : Region → Prop) (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : CPU) (es : Events) : Prop where
  launch : w.IntoFft b s u es 128
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Tabled w.req st m (view u)
  child : G1Fft.RISCV64.Admission rom (fftCtx w b u)

theorem AtFft.enter (a : w.AtFft b st m s) (setup : FftSetup rom w b m) :
    ToFft rom w b st m s (w.fftEntry s) (w.fftEvents s) := by
  have go := a.here.enter_fft
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  have fixed := a.stable.parent go.path keep
  have data := a.data.move w.layout.valid still
  have image := setup.image _ go.pc go.stack go.request fixed
  have count := (setup.count.stable fixed.frame).trans setup.value
  exact ⟨go,fixed,keep,data,go.admit_fft setup.count (setup.read _ fixed) setup.room image setup.back (data.inputs count)⟩

structure RanFft (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s t : CPU) (es : Events) : Prop where
  path : ∃ u front tail, es = front ++ tail ∧ w.IntoFft b s u front 128 ∧ w.FftPass b u t tail
  keep : Preserved w.req w.frame (view s) (view t)
  done : w.AtReversal b st m t

theorem ToFft.finish (a : ToFft rom w b st m s u es) (p : w.FftPass b u t fs) :
    w.RanFft b st m s t (es ++ fs) := by
  have keep := p.frame.keep w.layout (fun q hq => .inl (w.layout.valid.points_inside q hq))
  exact ⟨⟨u,es,fs,rfl,a.launch,p⟩,a.keep.trans keep,
    a.launch.back p.ret (p.ready a.launch.ready),a.stable.fft p keep,
    a.data.fft w.layout.valid (p.frame.keeps w.layout) p.result⟩

def fftBound := 7 + G1Fft.RISCV64.instructionBound 7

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

end Crypto.Kzg.Fk20.RISCV64
