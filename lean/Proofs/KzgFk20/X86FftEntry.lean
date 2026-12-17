import Proofs.KzgDomain.Qualified.X86Invocation
import Proofs.KzgG1Fft.X86Equal
import Proofs.KzgFk20.FftData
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
def fftAuth (w : Session) (b : Bool) (u : Cpu) : Authority where
  readable := (w.auth b).readable
  writable p := (w.auth b).writable p ∧ ((G1Fft.X86_64.layoutAt u).area.Contains p ∨ w.req.points.Contains p)
  executable := (w.auth b).executable

def fftCtx (w : Session) (b : Bool) (u : Cpu) : G1Fft.X86_64.Context :=
  ⟨u,7,w.adx,fftAuth w b u⟩

theorem IntoFft.request (a : w.IntoFft b s u es e) :
    G1Fft.X86_64.request u 7 = w.req.fft w.count := by
  rw [G1Fft.X86_64.request,a.arg0,a.arg1,a.arg2];rfl

theorem IntoFft.child (a : w.IntoFft b s u es e) (room : 2288 ≤ w.frame.child) :
    Child w.frame (G1Fft.X86_64.layoutAt u) := by
  apply w.layout.childStack 8
  · change u.regs.get .rsp = _
    rw [a.stack]
  · exact room
  · simp [G1Fft.X86_64.layoutAt]
  · simp [G1Fft.X86_64.layoutAt]


theorem IntoFft.fft_link (a : w.IntoFft b s u es e)
    (room : 2288 ≤ w.frame.child) (canonicalPC : canonical (link w.base .fft) = true) :
    G1Fft.X86_64.Link (fftCtx w b u) := by
  have l := w.layout
  have foot := l.good.link (by omega)
  have pin (i : Nat) (hi : i < 8) : (incoming u).Contains (u.regs.get .rsp + BitVec.ofNat 64 i) := by
    rw [incoming,a.stack]
    exact caller_region_contains_offset _ foot.valid i hi
  have inside (p) (hp : (incoming u).Contains p) := l.child p (foot.inside p (by rw [incoming,a.stack] at hp;exact hp))
  have sep : (G1Fft.X86_64.layoutAt u).area.Disjoint (incoming u) := by
    have enough : 2280 ≤ (u.regs.get .rsp).toNat := (a.child room).good.room
    have endAt := Crypto.HMACSHA256.frame_base_end (u.regs.get .rsp) 2280 enough
    intro p hp
    have lt : p.toNat < (u.regs.get .rsp-2280#64).toNat + 2280 := hp.1.2
    rw [show (u.regs.get .rsp-2280#64).toNat + 2280 = _ from endAt] at lt
    exact Nat.not_lt.mpr hp.2.1 lt
  refine ⟨?_,fun i hi => a.ready.read _ (.inl (.inr (inside _ (pin i hi)))),?_⟩
  · change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
    rw [a.ret];exact canonicalPC
  · intro i hi no
    exact no.2.elim (fun hit => sep _ ⟨hit,pin i hi⟩)
      (fun hit => l.apart _ (.inr (.inl (l.valid.points_inside _ hit))) (inside _ (pin i hi)))

structure FftImage (rom : Region → Prop) (w : Session) (b : Bool) (u : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (G1Fft.X86_64.instructions w.adx) u.rip u
  rights : CodeAuthority (G1Fft.X86_64.instructions w.adx) u.rip (fftAuth w b u)
  installed : G1Fft.X86_64.Installed rom (fftCtx w b u)


theorem IntoFft.admit_fft (a : w.IntoFft b s u es e) (lit : Literal w.req w.frame w.count)
    (load : ∀ p, (Region.mk w.count 8).Contains p → canonical p = true ∧ (w.auth b).readable p) (room : 2288 ≤ w.frame.child)
    (im : FftImage rom w b u) (canonicalPC : canonical (link w.base .fft) = true)
    (entry : (w.req.fft w.count).Inputs (view u)) :
    G1Fft.X86_64.Admission rom (fftCtx w b u) := by
  have l := w.layout
  have z := a.child room
  have eq : (fftCtx w b u).req = w.req.fft w.count := a.request
  have read (p) (hp : G1Fft.available (w.req.fft w.count) (G1Fft.X86_64.layoutAt u) p) :
      available w.req w.frame p ∨ (Region.mk w.count 8).Contains p := by
    rcases hp with ((roots|count)|state)|stack
    · exact .inl (.inl (.inr (.inl (l.valid.roots_inside p roots))))
    · exact .inr count
    · exact .inl (.inl (.inr (.inl (l.valid.points_inside p state))))
    · exact .inl (.inr (l.child _ (z.area.inside _ stack)))
  have write (p) (hp : w.req.points.Contains p ∨ (G1Fft.X86_64.layoutAt u).area.Contains p) :
      w.req.writable p ∨ w.frame.area.Contains p :=
    hp.elim (fun x => .inl (.inl (l.valid.points_inside _ x))) (fun x => .inr (l.child _ (z.area.inside _ x)))
  refine ⟨⟨?_,im.code,im.rights,?_,?_⟩,?_,a.live,?_,im.installed⟩
  · rw [eq];exact l.fft lit z (by simp [G1Fft.bias,G1Fft.X86_64.layoutAt])
  · intro p hp
    rw [eq] at hp
    exact ((read p hp).elim (fun x => a.ready.read p (.inl x)) (load p))
  · intro p hp
    rw [eq] at hp
    have ok := a.ready.write p (write p hp)
    exact ⟨ok.1,ok.2,Or.symm hp⟩
  · rw [eq];exact entry
  · exact a.fft_link room canonicalPC

#print axioms IntoFft.admit_fft

end Session

end Crypto.Kzg.Fk20.X86_64
