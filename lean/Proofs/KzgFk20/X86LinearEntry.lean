import Proofs.KzgDomain.Qualified.X86Invocation
import Proofs.KzgG1Lincomb.X86Equal
import Proofs.KzgFk20.LinearData
import Proofs.KzgFk20.X86Launch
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

open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (incoming)
def linearAuth (w : Session) (b : Bool) (u : Cpu) (e : Nat) : Authority where
  readable := (w.auth b).readable
  writable p := (w.auth b).writable p ∧ ((G1Lincomb.X86_64.layoutAt u).area.Contains p ∨ (w.req.combination e).writable p)
  executable := (w.auth b).executable

def linearCtx (w : Session) (b : Bool) (u : Cpu) (e : Nat) : G1Lincomb.X86_64.Context :=
  ⟨u,width e,G1Lincomb.required (width e),w.adx,linearAuth w b u e⟩

theorem IntoLinear.request (a : w.IntoLinear b s u es e) :
    G1Lincomb.X86_64.request u (width e) (G1Lincomb.required (width e)) = w.req.combination e := by
  rw [G1Lincomb.X86_64.request,a.arg0,a.arg1,a.arg2,a.arg3,a.arg4];rfl

theorem IntoLinear.child (a : w.IntoLinear b s u es e) (room : 1488 ≤ w.frame.child) :
    ChildFit w.frame (G1Lincomb.X86_64.layoutAt u) := by
  apply w.layout.fitStack 8
  · change u.regs.get .rsp = _
    rw [a.stack]
  · exact room
  · simp [G1Lincomb.X86_64.layoutAt]
  · simp [G1Lincomb.X86_64.layoutAt]


theorem IntoLinear.linear_link (a : w.IntoLinear b s u es e) (he : e < 63)
    (room : 1488 ≤ w.frame.child) (canonicalPC : canonical (link w.base .linear) = true) :
    G1Lincomb.X86_64.Link (linearCtx w b u e) := by
  have l := w.layout
  have foot := l.good.link (by omega)
  have pin (i : Nat) (hi : i < 8) : (incoming u).Contains (u.regs.get .rsp + BitVec.ofNat 64 i) := by
    rw [incoming,a.stack]
    exact caller_region_contains_offset _ foot.valid i hi
  have inside (p) (hp : (incoming u).Contains p) := l.child p (foot.inside p (by rw [incoming,a.stack] at hp;exact hp))
  have sep : (G1Lincomb.X86_64.layoutAt u).area.Disjoint (incoming u) := by
    have enough : 1480 ≤ (u.regs.get .rsp).toNat := (a.child room).good.room
    have endAt := Crypto.HMACSHA256.frame_base_end (u.regs.get .rsp) 1480 enough
    intro p hp
    have lt : p.toNat < (u.regs.get .rsp-1480#64).toNat + 1480 := hp.1.2
    rw [show (u.regs.get .rsp-1480#64).toNat + 1480 = _ from endAt] at lt
    exact Nat.not_lt.mpr hp.2.1 lt
  refine ⟨?_,fun i hi => a.ready.read _ (.inl (.inr (inside _ (pin i hi)))),?_⟩
  · change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
    rw [a.ret];exact canonicalPC
  · intro i hi no
    exact no.2.elim (fun hit => sep _ ⟨hit,pin i hi⟩)
      (fun hit => l.apart _ (.inr (.inl (l.linear_write he hit))) (inside _ (pin i hi)))

structure LinearImage (rom : Region → Prop) (w : Session) (b : Bool) (u : Cpu) (e : Nat) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (G1Lincomb.X86_64.instructions w.adx) u.rip u
  rights : CodeAuthority (G1Lincomb.X86_64.instructions w.adx) u.rip (linearAuth w b u e)
  installed : G1Lincomb.X86_64.Installed rom (linearCtx w b u e)


theorem IntoLinear.admit_linear (a : w.IntoLinear b s u es e) (he : e < 63) (room : 1488 ≤ w.frame.child)
    (im : LinearImage rom w b u e) (canonicalPC : canonical (link w.base .linear) = true)
    (entry : (w.req.combination e).Inputs (view u)) :
    G1Lincomb.X86_64.Admission rom (linearCtx w b u e) := by
  have l := w.layout
  have z := a.child room
  have eq : (linearCtx w b u e).req = w.req.combination e := a.request
  have read (p) (hp : G1Lincomb.available (w.req.combination e) (G1Lincomb.X86_64.layoutAt u) p) :
      available w.req w.frame p :=
    hp.elim (fun x => .inl (l.linear_live he x)) (fun x => .inr (l.child _ (z.area.inside _ x)))
  have write (p) (hp : (w.req.combination e).writable p ∨ (G1Lincomb.X86_64.layoutAt u).area.Contains p) :
      w.req.writable p ∨ w.frame.area.Contains p :=
    hp.elim (fun x => .inl (.inl (l.linear_write he x))) (fun x => .inr (l.child _ (z.area.inside _ x)))
  refine ⟨⟨?_,im.code,im.rights,?_,?_⟩,?_,a.live,?_,im.installed⟩
  · rw [eq];exact l.linear he z
  · intro p hp
    rw [eq] at hp
    exact (a.ready.read p (.inl (read p hp)))
  · intro p hp
    rw [eq] at hp
    have ok := a.ready.write p (write p hp)
    exact ⟨ok.1,ok.2,Or.symm hp⟩
  · rw [eq];exact entry
  · exact a.linear_link he room canonicalPC

#print axioms IntoLinear.admit_linear

end Session

end Crypto.Kzg.Fk20.X86_64
