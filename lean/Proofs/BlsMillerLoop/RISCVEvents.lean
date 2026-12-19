import Proofs.BlsMillerLoop.RISCVInvoke

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op execute observations DataGrants)

def Site.trace (k : Site) (s : Crypto.RISCV64.CPU) : Trace :=
  observations k.args s ++ [k.branch.accesses (execute k.args s)]

theorem Site.limit (k : Site) (s : Crypto.RISCV64.CPU) : (k.trace s).length ≤ 5 := by
  cases k
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 4 ≤ 5)
  · exact (by decide : 4 ≤ 5)
  · exact (by decide : 4 ≤ 5)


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
    (p : Prepared s (execute k.args s) (BitVec.ofNat 64 k.argBytes))
    (post : Returned (k.child base s) t) :
    Carried s t ∧ t.pc = base + BitVec.ofNat 64 (k.offset + 4) ∧
      t.reg 2 = s.reg 2 :=
  resume p post

#print axioms Site.limit
#print axioms Site.public
#print axioms Site.target
#print axioms Site.resume_at

end Crypto.BlsMillerLoop.RISCV64
