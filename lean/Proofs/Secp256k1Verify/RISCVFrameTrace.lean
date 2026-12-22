import Proofs.Secp256k1Verify.RISCVWriteCode

namespace Crypto.Secp256k1.Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar public_fragment projectAll observations observations_append)
open Crypto.Poly1305.RISCV64 (publicPath PublicFlow)

set_option maxRecDepth 21000
set_option maxHeartbeats 3200000

private theorem stack_flow {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    PublicFlow [2#5] s t := by
  refine ⟨pc, ?_⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  exact sp

theorem save_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations saveCode s = observations saveCode t := by
  have cert : ((projectAll saveCode).bind fun ops => publicPath ops [2#5]) = some [2#5] := by
    decide +kernel
  exact (public_fragment (stack_flow pc sp) cert).1

theorem restore_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations restoreCode s = observations restoreCode t := by
  let loads := restoreCode.take 14
  have cert : ((projectAll loads).bind fun ops => publicPath ops [2#5]) = some [2#5] := by
    unfold loads; decide +kernel
  have checked := public_fragment (stack_flow pc sp) cert
  have split : restoreCode = loads ++ [scalar .ret 2] := by unfold loads; decide +kernel
  rw [split, observations_append, observations_append, checked.1]
  change _ ++ [[Access.fetch (execute loads s).pc 2]] = _ ++ [[Access.fetch (execute loads t).pc 2]]
  rw [checked.2.pc]

end Crypto.Secp256k1.Verify.RISCV64
