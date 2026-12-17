import Proofs.KzgRootsOfUnity.Qualified.ARMInvocation
import Proofs.KzgG1Lincomb.ARMEqual
import Proofs.KzgFk20.LinearData
import Proofs.KzgFk20.ARMLaunch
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

noncomputable def linearCtx (w : Session) (b : Bool) (u : State) (e : Nat) : G1Lincomb.ARM64.Context :=
  ⟨Crypto.BlsFp12Mul.ARM64.view (linearScope w.req w.frame e) u,width e,G1Lincomb.required (width e)⟩

theorem IntoLinear.request (a : w.IntoLinear b s u es e) :
    G1Lincomb.ARM64.request u (width e) (G1Lincomb.required (width e)) = w.req.combination e := by
  rw [G1Lincomb.ARM64.request,a.arg0,a.arg1,a.arg2,a.arg3,a.arg4];rfl

theorem IntoLinear.child (a : w.IntoLinear b s u es e) (room : 1520 ≤ w.frame.child) :
    ChildFit w.frame (G1Lincomb.ARM64.layoutAt u) := by
  apply w.layout.fitStack 0
  · change u.sp = _
    rw [a.stack];simp
  · exact room
  · simp [G1Lincomb.ARM64.layoutAt]
  · simp [G1Lincomb.ARM64.layoutAt]


structure LinearImage (rom : Region → Prop) (w : Session) (b : Bool) (u : State) (e : Nat) : Prop where
  code : (G1Lincomb.ARM64.wrapper u.pc).CodeLoaded (linearCtx w b u e).entry.mem
  installed : G1Lincomb.ARM64.Installed rom (linearCtx w b u e)


theorem IntoLinear.admit_linear (a : w.IntoLinear b s u es e) (he : e < 63) (room : 1520 ≤ w.frame.child)
    (im : LinearImage rom w b u e)
    (entry : (w.req.combination e).Inputs (view u)) :
    G1Lincomb.ARM64.Admission rom (linearCtx w b u e) := by
  have l := w.layout
  have z := a.child room
  have eq : (linearCtx w b u e).req = w.req.combination e := a.request
  have read (p) (hp : G1Lincomb.available (w.req.combination e) (G1Lincomb.ARM64.layoutAt u) p) :
      available w.req w.frame p :=
    hp.elim (fun x => .inl (l.linear_live he x)) (fun x => .inr (l.child _ (z.area.inside _ x)))
  have write (p) (hp : (w.req.combination e).writable p ∨ (G1Lincomb.ARM64.layoutAt u).area.Contains p) :
      w.req.writable p ∨ w.frame.area.Contains p :=
    hp.elim (fun x => .inl (.inl (l.linear_write he x))) (fun x => .inr (l.child _ (z.area.inside _ x)))
  refine ⟨⟨?_,im.code,?_,?_⟩,?_,a.live,?_,im.installed⟩
  · rw [eq];exact l.linear he z
  · intro p hp
    rw [eq] at hp
    exact restrict_byte_read (linear_held _ _ _ _) (a.ready.read p (.inl (read p hp)))
  · intro p hp
    rw [eq] at hp
    have ok := a.ready.write p (write p hp)
    exact restrict_byte_write (sc := linearScope w.req w.frame e)
      (hp.elim (fun x => .inr x) (fun x => .inl (z.area.inside _ x))) ok
  · rw [eq];exact restrict_linear entry (linearScope w.req w.frame e)
  · constructor
    change u.spAligned = true
    have al : u.sp.toNat % 16 = 0 := by rw [a.stack];exact l.stack
    simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask al]

#print axioms IntoLinear.admit_linear

end Session

end Crypto.Kzg.Fk20.ARM64
