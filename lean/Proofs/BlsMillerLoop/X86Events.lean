import Proofs.BlsMillerLoop.X86Invoke

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed observations Grants)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

def Site.trace (k : Site) (base : Word) (s : X86.Cpu) : List Crypto.X86_64.Event :=
  observations k.args s ++
    [(base + BitVec.ofNat 64 k.offset,k.branch,[⟨true,s.regs.get .rsp - 8#64,8⟩])]

theorem Site.limit (k : Site) (base : Word) (s : X86.Cpu) : (k.trace base s).length ≤ 5 := by
  cases k
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 4 ≤ 5)
  · exact (by decide : 5 ≤ 5)
  · exact (by decide : 4 ≤ 5)
  · exact (by decide : 4 ≤ 5)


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
    (p : Prepared s (execute k.args s) (BitVec.ofNat 64 k.argBytes))
    (post : Returned (k.child base s) t) :
    Carried s t ∧ t.rip = base + BitVec.ofNat 64 (k.offset + 5) ∧
      t.regs.get .rsp = s.regs.get .rsp :=
  resume p post

#print axioms Site.limit
#print axioms Site.public
#print axioms Site.target
#print axioms Site.resume_at

end Crypto.BlsMillerLoop.X86_64
