import Proofs.BlsPairingCheck.RISCVInvoke
import Proofs.BlsPairingCheck.RISCVSelect

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned resume entered entered_saved call_link)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

def Site.trace (k : Site) (s : Crypto.RISCV64.CPU) : Trace :=
  nativeEvents (observations k.segment s)

theorem Site.limit (k : Site) (s : Crypto.RISCV64.CPU) : (k.trace s).length ≤ 7 := by
  cases k
  · exact (by decide : 7 ≤ 7)
  · exact (by decide : 3 ≤ 7)
  · exact (by decide : 7 ≤ 7)
  · exact (by decide : 3 ≤ 7)
  · exact (by decide : 4 ≤ 7)
  · exact (by decide : 4 ≤ 7)

theorem Site.public (k : Site) {s t : Crypto.RISCV64.CPU} (pc : s.pc = t.pc)
     :
    k.trace s = k.trace t := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases k <;> rfl

theorem Site.target (k : Site) (base : Word) (s : Crypto.RISCV64.CPU) :
    (k.child base s).pc = base + BitVec.ofInt 64 k.delta := rfl

theorem Site.resume_at {s t : Crypto.RISCV64.CPU} {base : Word} (k : Site)
    (p : BlsMillerLoop.RISCV64.Prepared s (runDecoded k.args s) (BitVec.ofNat 64 k.argBytes))
    (post : Returned (k.child base s) t) :
    Carried s t ∧ t.pc = base + BitVec.ofNat 64 (k.offset + 4) ∧
      t.reg 2 = s.reg 2 :=
  resume p post

def Site.linkValue (site : Site) (base : Word) := base + BitVec.ofNat 64 (site.offset + 4)

theorem Site.link (site : Site) (base : Word) (s : Crypto.RISCV64.CPU) :
    let u := site.child base s
    u.reg 1 = site.linkValue base :=
  call_link _ _ _ _

theorem Preserved.of_carried {s t : Crypto.RISCV64.CPU} (r : Carried s t)
    (sp : t.reg 2 = s.reg 2) :
    Preserved s t :=
  ⟨sp,r.s3,r.s4⟩

#print axioms Site.limit
#print axioms Site.public
#print axioms Site.target
#print axioms Site.resume_at
#print axioms Site.link
#print axioms Preserved.of_carried

end Crypto.BlsPairingCheck.RISCV64
