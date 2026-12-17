import Proofs.KzgFk20.X86LinearReturn
import Proofs.KzgEvaluate.X86Overlay
import Proofs.KzgFk20.X86FftEntry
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

structure FftPass (w : Session) (b : Bool) (u t : Cpu) (fs : Events) : Prop where
  path : G1Fft.X86_64.LocalPath (fftCtx w b u) u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) w.req.points.Contains
  result : (w.req.fft w.count).Result (view u) (view t)

theorem IntoFft.fft_pass (a : w.IntoFft b s u es e) (room : 2288 ≤ w.frame.child)
    (run : G1Fft.X86_64.LocalPath (fftCtx w b u) (fftCtx w b u).entry fs v)
    (res : G1Fft.X86_64.Result (fftCtx w b u) v) :
    ∃ t, w.FftPass b u t fs := by
  have eq : (fftCtx w b u).req = w.req.fft w.count := a.request
  have answer := res.output
  rw [eq] at answer

  have stable : ReturnFrame w.req w.frame (view u) (view v) w.req.points.Contains := by
    refine ⟨fun p hp no => Evaluate.X86_64.same_cells (run.keeps_unwritable p ?_)⟩
    intro hit
    exact hit.2.elim (fun x => hp ((a.child room).area.inside p x)) no
  have ret : ChildReturn u v := ⟨res.pc,res.stack,res.live,res.saved 0,res.saved 1,res.saved 2,res.saved 3,res.saved 4,res.saved 5⟩
  exact ⟨v,run,ret,stable,answer⟩

theorem fft_pair (a : w.IntoFft b s u es e) (g : w.IntoFft b' t v es e) (room : 2288 ≤ w.frame.child)
    (l : G1Fft.X86_64.Admission rom (fftCtx w b u)) (r : G1Fft.X86_64.Admission rom (fftCtx w b' v)) :
    ∃ x y fs, w.FftPass b u x fs ∧ w.FftPass b' v y fs ∧
      fs.length ≤ G1Fft.X86_64.instructionBound 7 := by
  have p : (fftCtx w b u).req = w.req.fft w.count := a.request
  have q : (fftCtx w b' v).req = w.req.fft w.count := g.request
  have pub : G1Fft.X86_64.Public (fftCtx w b u) (fftCtx w b' v) := by
    refine ⟨?_,?_,?_,rfl⟩
    · rw [p,q]
    · change G1Fft.X86_64.layoutAt u = G1Fft.X86_64.layoutAt v
      rw [G1Fft.X86_64.layoutAt,G1Fft.X86_64.layoutAt,a.stack,g.stack]
    · change u.rip = v.rip
      rw [a.pc,g.pc]
  obtain ⟨_,_,ts,f,h,n,x,y⟩ := G1Fft.X86_64.local_pair pub l r
  obtain ⟨_,j⟩ := a.fft_pass room f x
  obtain ⟨_,k⟩ := g.fft_pass room h y
  exact ⟨_,_,ts,j,k,n⟩

theorem FftPass.ready (p : w.FftPass b u t fs) (a : w.Ready b u) : w.Ready b t :=
  a.transport (fun ptr no => p.path.keeps_unwritable ptr (fun h => no h.1))

theorem StableAt.fft (a : w.StableAt m u) (p : w.FftPass b u t fs)
    (keep : Preserved w.req w.frame (view u) (view t)) : w.StableAt m t :=
  ⟨fun q h k => (keep.frame q h k).trans (a.frame q h k)⟩

#print axioms fft_pair
#print axioms FftPass.ready

end Session

end Crypto.Kzg.Fk20.X86_64
