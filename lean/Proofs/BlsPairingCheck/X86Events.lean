import Proofs.BlsPairingCheck.X86Invoke
import Proofs.BlsPairingCheck.X86Select

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned resume entered entered_saved call_link)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations)

def Site.trace (k : Site) (base : Word) (s : X86.Cpu) : List Crypto.X86_64.Event :=
  observations k.args s ++
    [(base + BitVec.ofNat 64 k.offset,k.branch,[⟨true,s.regs.get .rsp - 8#64,8⟩])]

theorem Site.limit (k : Site) (base : Word) (s : X86.Cpu) : (k.trace base s).length ≤ 7 := by
  rw [trace,List.length_append,List.length_singleton,Crypto.BlsFp12CyclotomicPow.X86_64.observations_length]
  cases k <;> decide

set_option maxHeartbeats 400000 in
theorem Site.public (k : Site) (base : Word) {s t : X86.Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    k.trace base s = k.trace base t := by

  simp only [trace,sp]
  congr 1
  cases s
  cases t
  simp only at pc ls lt
  subst_vars
  cases k <;> rfl

theorem Site.target (k : Site) (base : Word) (s : X86.Cpu) :
    (k.child base s).rip = base + BitVec.ofInt 64 k.delta := rfl

theorem Site.resume_at {s t : X86.Cpu} {base : Word} (k : Site)
    (p : BlsMillerLoop.X86_64.Prepared s (execute k.args s) (BitVec.ofNat 64 k.argBytes))
    (post : Returned (k.child base s) t) :
    Carried s t ∧ t.rip = base + BitVec.ofNat 64 (k.offset + 5) ∧
      t.regs.get .rsp = s.regs.get .rsp :=
  resume p post

def Site.linkValue (site : Site) (base : Word) := base + BitVec.ofNat 64 (site.offset + 5)

theorem Site.link (site : Site) (base : Word) (s : X86.Cpu) :
    let u := site.child base s
    u.mem.readSize .q (u.regs.get .rsp) = site.linkValue base :=
  call_link base site.offset site.delta (execute site.args s)

omit [FeatureProfile] in
theorem Preserved.of_carried {s t : X86.Cpu} (_r : Carried s t)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (live : t.ms = s.ms) :
    Preserved s t :=
  ⟨sp,live⟩

#print axioms Site.limit
#print axioms Site.public
#print axioms Site.target
#print axioms Site.resume_at
#print axioms Site.link
#print axioms Preserved.of_carried

end Crypto.BlsPairingCheck.X86_64
