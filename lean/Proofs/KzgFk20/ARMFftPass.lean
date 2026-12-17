import Proofs.BlsG1Compress.ARMPlatform
import Proofs.KzgFk20.ARMLinearReturn
import Proofs.KzgFk20.ARMFftEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

structure FftPass (w : Session) (b : Bool) (u t : State) (fs : Events) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (G1Fft.ARM64.programs u.pc) u fs t
  platform : Crypto.BlsG1Compress.ARM64.Platform u t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) w.req.points.Contains
  result : (w.req.fft w.count).Result (view u) (view t)

theorem IntoFft.fft_pass (a : w.IntoFft b s u es e) (room : 2368 ≤ w.frame.child)
    (run : G1Fft.ARM64.LocalPath (fftCtx w b u) (fftCtx w b u).entry fs v)
    (res : G1Fft.ARM64.Result (fftCtx w b u) v) :
    ∃ t, w.FftPass b u t fs := by
  have eq : (fftCtx w b u).req = w.req.fft w.count := a.request
  have answer := res.output
  rw [eq] at answer
  have walk : Crypto.ARM64.Linked.LinkedExecution (G1Fft.ARM64.programs u.pc) (fftCtx w b u).entry fs v := run.1
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := fftScope w.req w.frame) walk u rfl
  subst v
  have stable : ReturnFrame w.req w.frame (view u) (view t) w.req.points.Contains :=
    ⟨fun p hp no => frame p (fun x => x.elim hp no)⟩
  have ret : ChildReturn u t := ⟨res.pc,res.stack,res.live,res.saved 2,res.saved 3,res.saved 4,res.saved 5,res.saved 6,res.saved 7,res.saved 8⟩
  exact ⟨t,path,Crypto.BlsG1Compress.ARM64.platform_of_view (fftScope w.req w.frame) run.2,ret,stable,fft_result (fftScope w.req w.frame) answer⟩

theorem fft_pair (a : w.IntoFft b s u es e) (g : w.IntoFft b' t v es e) (room : 2368 ≤ w.frame.child)
    (l : G1Fft.ARM64.Admission rom (fftCtx w b u)) (r : G1Fft.ARM64.Admission rom (fftCtx w b' v)) :
    ∃ x y fs, w.FftPass b u x fs ∧ w.FftPass b' v y fs ∧
      fs.length ≤ G1Fft.ARM64.instructionBound 7 := by
  have p : (fftCtx w b u).req = w.req.fft w.count := a.request
  have q : (fftCtx w b' v).req = w.req.fft w.count := g.request
  have pub : G1Fft.ARM64.Public (fftCtx w b u) (fftCtx w b' v) := by
    refine ⟨?_,?_,?_⟩
    · rw [p,q]
    · change G1Fft.ARM64.layoutAt u = G1Fft.ARM64.layoutAt v
      rw [G1Fft.ARM64.layoutAt,G1Fft.ARM64.layoutAt,a.stack,g.stack]
    · change u.pc = v.pc
      rw [a.pc,g.pc]
  obtain ⟨_,_,ts,f,h,n,x,y⟩ := G1Fft.ARM64.local_pair pub l r (a.ret.trans g.ret.symm)
  obtain ⟨_,j⟩ := a.fft_pass room f x
  obtain ⟨_,k⟩ := g.fft_pass room h y
  exact ⟨_,_,ts,j,k,n⟩

theorem FftPass.ready (p : w.FftPass b u t fs) (a : w.Ready b u) : w.Ready b t :=
  a.transport p.path

theorem StableAt.fft (a : w.StableAt m u) (p : w.FftPass b u t fs)
    (keep : Preserved w.req w.frame (view u) (view t)) : w.StableAt m t :=
  ⟨fun q h k => (keep.frame q h k).trans (a.frame q h k),fun q => (p.path.keeps_permissions q).trans (a.perm q)⟩

#print axioms fft_pair
#print axioms FftPass.ready

end Session

end Crypto.Kzg.Fk20.ARM64
