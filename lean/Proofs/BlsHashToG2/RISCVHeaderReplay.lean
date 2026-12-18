import Proofs.BlsHashToG2.RISCVPrologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)

theorem gate_pair {base : Addr} {s t : CPU}
    (pcS : s.pc = base+36#64) (pcT : t.pc = base+36#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (codeS : CodeGrants riscvInstructions base s) (codeT : CodeGrants riscvInstructions base t)
    (hs : HeaderAccess s) (ht : HeaderAccess t)
    (m : s.reg 9 = t.reg 9) (d : s.reg 18 = t.reg 18) (w : s.reg 19 = t.reg 19) :
    ∃ e, List.length e = 7 ∧ Replay base s e (afterGate s) ∧ Replay base t e (afterGate t) := by
  have h := header_linked s pcS imageS codeS hs.grants
  have k := header_linked t pcT imageT codeT ht.grants
  have eq : gateLog s = gateLog t := by rw [gateLog,gateLog,m,d,w,pcS,pcT]
  exact ⟨_,rfl,h,eq.symm ▸ k⟩

#print axioms gate_pair

end Crypto.BlsHashToG2.RISCV64.Wrapper
