import Proofs.Secp256k1Verify.X86Saved

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open ECDH.X86_64 (combine combine_effect)

theorem zero_effect (first : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (if first then 1021#64 else 910#64)) = true) :
    GateResult s (runOps (zeroGate first) s)
      (s.rip + if (limbs s).value = 0 then (if first then 1021#64 else 910#64) else 18#64) := by
  let t := runOps combine s
  have c : ECDH.X86_64.Combined s t := combine_effect s live
  rw [zeroGate,execute_append]
  change GateResult s (X86.step _ t) _
  rw [step_jcc _ _ c.live (by intro _; rw [c.pc]; cases first <;> simp [BitVec.add_assoc] at target ⊢ <;> exact target)]
  refine ⟨⟨c.regs .rsp (by decide),
    c.regs .r13 (by decide),
    c.regs .r14 (by decide),
    c.regs .rbx (by decide),
    c.regs .r15 (by decide),
    c.regs .rbp (by decide),c.live⟩,?_,c.memory,?_⟩
  · change limbs t = _
    simp (config := {decide := true}) [limbs,c.regs]
  · change (if Cc.e.eval t.flags then _ else t.rip + 6#64) = _
    cases first <;> simp [Cc.eval,c.zero,limbOr_zero,c.pc,BitVec.add_assoc] <;> split <;> rfl

end Crypto.Secp256k1.Verify.X86_64
