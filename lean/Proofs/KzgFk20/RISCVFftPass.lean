import Proofs.KzgFk20.RISCVLinearReturn
import Proofs.KzgFk20.RISCVFftEntry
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

structure FftPass (w : Session) (b : Bool) (u t : CPU) (fs : Events) : Prop where
  path : Crypto.RISCV64.Linked.Replay (G1Fft.RISCV64.images u) u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) w.req.points.Contains
  result : (w.req.fft w.count).Result (view u) (view t)

theorem IntoFft.fft_pass (a : w.IntoFft b s u es e) (room : 2480 ≤ w.frame.child)
    (run : G1Fft.RISCV64.LocalPath (fftCtx w b u) (fftCtx w b u).entry fs v)
    (res : G1Fft.RISCV64.Result (fftCtx w b u) v) :
    ∃ t, w.FftPass b u t fs := by
  have eq : (fftCtx w b u).req = w.req.fft w.count := a.request
  have answer := res.output
  rw [eq] at answer
  have walk := G1Fft.RISCV64.Walk.linked (base := u) run
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsG1Mul.Standard.RISCV64.restore_replay
    (scope := fftScope w.req w.frame) walk u rfl
  subst v
  have stable : ReturnFrame w.req w.frame (view u) (view t) w.req.points.Contains :=
    ⟨fun p hp no => frame p (fun x => x.elim hp no)⟩
  have ret : ChildReturn u t := ⟨res.pc,res.stack,res.saved 2,res.saved 3,res.saved 4,res.saved 5,res.saved 6,res.saved 7,res.saved 8⟩
  exact ⟨t,path,ret,stable,fft_result (fftScope w.req w.frame) answer⟩

theorem fft_pair (a : w.IntoFft b s u es e) (g : w.IntoFft b' t v es e) (room : 2480 ≤ w.frame.child)
    (l : G1Fft.RISCV64.Admission rom (fftCtx w b u)) (r : G1Fft.RISCV64.Admission rom (fftCtx w b' v)) :
    ∃ x y fs, w.FftPass b u x fs ∧ w.FftPass b' v y fs ∧
      fs.length ≤ G1Fft.RISCV64.instructionBound 7 := by
  have p : (fftCtx w b u).req = w.req.fft w.count := a.request
  have q : (fftCtx w b' v).req = w.req.fft w.count := g.request
  have pub : G1Fft.RISCV64.Public (fftCtx w b u) (fftCtx w b' v) := by
    refine ⟨?_,?_,?_⟩
    · rw [p,q]
    · change G1Fft.RISCV64.layoutAt u = G1Fft.RISCV64.layoutAt v
      rw [G1Fft.RISCV64.layoutAt,G1Fft.RISCV64.layoutAt,a.stack,g.stack]
    · change u.pc = v.pc
      rw [a.pc,g.pc]
  obtain ⟨_,_,ts,f,h,n,x,y⟩ := G1Fft.RISCV64.local_pair pub l r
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

end Crypto.Kzg.Fk20.RISCV64
