import Proofs.KzgG1Lincomb.RISCVEqual
import Proofs.KzgFk20.LinearData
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

noncomputable def linearCtx (w : Session) (b : Bool) (u : CPU) (e : Nat) : G1Lincomb.RISCV64.Context :=
  ⟨Crypto.BlsFp6Mul.RISCV64.view (linearScope w.req w.frame e) u,width e,G1Lincomb.required (width e)⟩

theorem IntoLinear.request (a : w.IntoLinear b s u es e) :
    G1Lincomb.RISCV64.request u (width e) (G1Lincomb.required (width e)) = w.req.combination e := by
  rw [G1Lincomb.RISCV64.request,a.arg0,a.arg1,a.arg2,a.arg3,a.arg4];rfl

theorem IntoLinear.child (a : w.IntoLinear b s u es e) (room : 1616 ≤ w.frame.child) :
    ChildFit w.frame (G1Lincomb.RISCV64.layoutAt u) := by
  apply w.layout.fitStack 0
  · change u.reg 2#5 = _
    rw [a.stack];simp
  · exact room
  · simp [G1Lincomb.RISCV64.layoutAt]
  · simp [G1Lincomb.RISCV64.layoutAt]


structure LinearImage (rom : Region → Prop) (w : Session) (b : Bool) (u : CPU) (e : Nat) : Prop where
  code : Loaded (G1Lincomb.RISCV64.imagesAt u.pc) (linearCtx w b u e).entry.mem
  exec : CodeGrants G1Lincomb.Image.riscvInstructions u.pc (linearCtx w b u e).entry
  installed : G1Lincomb.RISCV64.Installed rom (linearCtx w b u e)


theorem IntoLinear.admit_linear (a : w.IntoLinear b s u es e) (he : e < 63) (room : 1616 ≤ w.frame.child)
    (im : LinearImage rom w b u e) (aligned : link w.base .linear &&& ~~~(1#64) = link w.base .linear)
    (entry : (w.req.combination e).Inputs (view u)) :
    G1Lincomb.RISCV64.Admission rom (linearCtx w b u e) := by
  have l := w.layout
  have z := a.child room
  have eq : (linearCtx w b u e).req = w.req.combination e := a.request
  have read (p) (hp : G1Lincomb.available (w.req.combination e) (G1Lincomb.RISCV64.layoutAt u) p) :
      available w.req w.frame p :=
    hp.elim (fun x => .inl (l.linear_live he x)) (fun x => .inr (l.child _ (z.area.inside _ x)))
  have write (p) (hp : (w.req.combination e).writable p ∨ (G1Lincomb.RISCV64.layoutAt u).area.Contains p) :
      w.req.writable p ∨ w.frame.area.Contains p :=
    hp.elim (fun x => .inl (.inl (l.linear_write he x))) (fun x => .inr (l.child _ (z.area.inside _ x)))
  refine ⟨⟨?_,im.code,im.exec,?_,?_⟩,?_,a.live,?_,im.installed⟩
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
    change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.ret];exact aligned

#print axioms IntoLinear.admit_linear

end Session

end Crypto.Kzg.Fk20.RISCV64
