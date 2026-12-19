import Proofs.Secp256k1Verify.X86Half

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)


theorem boundS_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 892#64) = true)
    (half : (readLimbs (byteView s.mem) (s.rip + 6305#64)).value = order / 2) :
    GateResult s (runOps boundS s)
      (s.rip + if order / 2 < (limbs s).value then 892#64 else 40#64) := by
  let t := runOps (loadHalf ++ compareHalf) s
  obtain ⟨c,k⟩ := half_effect s live
  have flag : t.flags.cf = true ↔ order / 2 < (limbs s).value := by
    rw [k,borrow_limbs,half]
  have loc : t.rip + 6#64 + 852#64 = s.rip + 892#64 := by rw [c.pc]; bv_omega
  rw [boundS,execute_append]
  change GateResult s (X86.step _ t) _
  rw [step_jcc _ _ c.live (by intro _; exact loc.symm ▸ target)]
  refine ⟨⟨c.stack,c.digest,c.signature,c.output,c.pool,c.flag,c.live⟩,c.words,c.memory,?_⟩
  change (if Cc.b.eval t.flags then _ else t.rip + 6#64) = _
  simp only [t]
  simp only [Cc.eval,← flag,c.pc,BitVec.add_assoc]
  cases (runOps (loadHalf ++ compareHalf) s).flags.cf <;> rfl

end Crypto.Secp256k1.Verify.X86_64
