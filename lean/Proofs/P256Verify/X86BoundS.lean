import Proofs.P256Verify.X86Saved

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.P256.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Sign.X86_64 (compareModulus compare_effect modulusWordsAt)

theorem boundS_effect (s : Cpu) (live : s.ms = none)
    (table : modulusWordsAt s = orderWords) (target : canonical (s.rip + 885#64) = true) :
    GateResult s (runOps boundS s)
      (s.rip + if (limbs s).value < order then 33#64 else 885#64) := by
  let t := runOps compareModulus s
  have c : Sign.X86_64.Comparison s t := compare_effect s live
  have flag : t.flags.cf = true ↔ (limbs s).value < order := by
    rw [c.borrow,borrow_limbs,table,orderWords_value,show PublicKey.order = order from rfl]
  have loc : t.rip + 6#64 + 852#64 = s.rip + 885#64 := by rw [c.pc]; bv_omega
  rw [boundS,execute_append]
  change GateResult s (X86.step _ t) _
  rw [step_jcc _ _ c.live (by intro _; exact loc.symm ▸ target)]
  refine ⟨⟨c.saved .rsp (by decide),
    c.saved .r13 (by decide),
    c.saved .r14 (by decide),
    c.saved .rbx (by decide),
    c.saved .r15 (by decide),
    c.saved .rbp (by decide),c.live⟩,?_,c.memory,?_⟩
  · change limbs t = _
    simp (config := {decide := true}) [limbs,c.saved]
  · change (if Cc.ae.eval t.flags then _ else t.rip + 6#64) = _
    simp only [Cc.eval,← flag,c.pc,BitVec.add_assoc]
    cases t.flags.cf <;> rfl

end Crypto.P256.Verify.X86_64
