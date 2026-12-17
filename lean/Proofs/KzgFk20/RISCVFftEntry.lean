import Proofs.KzgG1Fft.RISCVEqual
import Proofs.KzgFk20.FftData
import Proofs.KzgFk20.RISCVLaunch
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
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.Linked (Loaded)

noncomputable def fftCtx (w : Session) (b : Bool) (u : CPU) : G1Fft.RISCV64.Context :=
  ⟨Crypto.BlsFp6Mul.RISCV64.view (fftScope w.req w.frame) u,7⟩

theorem IntoFft.request (a : w.IntoFft b s u es e) :
    G1Fft.RISCV64.request u 7 = w.req.fft w.count := by
  rw [G1Fft.RISCV64.request,a.arg0,a.arg1,a.arg2];rfl

theorem IntoFft.child (a : w.IntoFft b s u es e) (room : 2480 ≤ w.frame.child) :
    Child w.frame (G1Fft.RISCV64.layoutAt u) := by
  apply w.layout.childStack 0
  · change u.reg 2#5 = _
    rw [a.stack];simp
  · exact room
  · simp [G1Fft.RISCV64.layoutAt]
  · simp [G1Fft.RISCV64.layoutAt]


structure FftImage (rom : Region → Prop) (w : Session) (b : Bool) (u : CPU) : Prop where
  code : Loaded (G1Fft.RISCV64.imagesAt u.pc) (fftCtx w b u).entry.mem
  exec : CodeGrants G1Fft.Image.riscvInstructions u.pc (fftCtx w b u).entry
  installed : G1Fft.RISCV64.Installed rom (fftCtx w b u)


theorem IntoFft.admit_fft (a : w.IntoFft b s u es e) (lit : Literal w.req w.frame w.count)
    (load : ∀ p, (Region.mk w.count 8).Contains p → u.mem.canRead p 1 = true) (room : 2480 ≤ w.frame.child)
    (im : FftImage rom w b u) (aligned : link w.base .fft &&& ~~~(1#64) = link w.base .fft)
    (entry : (w.req.fft w.count).Inputs (view u)) :
    G1Fft.RISCV64.Admission rom (fftCtx w b u) := by
  have l := w.layout
  have z := a.child room
  have eq : (fftCtx w b u).req = w.req.fft w.count := a.request
  have read (p) (hp : G1Fft.available (w.req.fft w.count) (G1Fft.RISCV64.layoutAt u) p) :
      available w.req w.frame p ∨ (Region.mk w.count 8).Contains p := by
    rcases hp with ((roots|count)|state)|stack
    · exact .inl (.inl (.inr (.inl (l.valid.roots_inside p roots))))
    · exact .inr count
    · exact .inl (.inl (.inr (.inl (l.valid.points_inside p state))))
    · exact .inl (.inr (l.child _ (z.area.inside _ stack)))
  have write (p) (hp : w.req.points.Contains p ∨ (G1Fft.RISCV64.layoutAt u).area.Contains p) :
      w.req.writable p ∨ w.frame.area.Contains p :=
    hp.elim (fun x => .inl (.inl (l.valid.points_inside _ x))) (fun x => .inr (l.child _ (z.area.inside _ x)))
  refine ⟨⟨?_,im.code,im.exec,?_,?_⟩,?_,a.live,?_,im.installed⟩
  · rw [eq];exact l.fft lit z (by simp [G1Fft.bias,G1Fft.RISCV64.layoutAt])
  · intro p hp
    rw [eq] at hp
    exact restrict_byte_read (fft_held _ _ _) ((read p hp).elim (fun x => a.ready.read p (.inl x)) (load p))
  · intro p hp
    rw [eq] at hp
    have ok := a.ready.write p (write p hp)
    exact restrict_byte_write (sc := fftScope w.req w.frame)
      (hp.elim (fun x => .inr x) (fun x => .inl (z.area.inside _ x))) ok
  · rw [eq];exact restrict_fft entry (fftScope w.req w.frame)
  · constructor
    change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.ret];exact aligned

#print axioms IntoFft.admit_fft

end Session

end Crypto.Kzg.Fk20.RISCV64
