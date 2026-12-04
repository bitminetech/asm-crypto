import Proofs.BlsG1Neg.RISCV64Scope

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64
  (loaded CodeGrants Op Replay DataGrants fragment_replay loaded_after_instruction)
open Crypto.Keccak256 (byteLength)

theorem replay_keeps_code {base protectedBase : Addr} {bytes protectedBytes : List (Array UInt8)}
    {s t : CPU} {ops : List Op} {events : List (List Access)}
    (run : Replay bytes base s ops events t)
    (image : loaded protectedBytes protectedBase s)
    (grants : CodeGrants protectedBytes protectedBase s) :
    loaded protectedBytes protectedBase t ∧ CodeGrants protectedBytes protectedBase t := by
  induction run with
  | nil => exact ⟨image, grants⟩
  | step _ access _ ih =>
    exact ih (loaded_after_instruction image grants access) (grants.keep _)

theorem Invocation.callee_code_grants {base : Addr} (c : Invocation base) :
    CodeGrants fpCode (calleeBase base) c.cpu := by
  refine ⟨?_, (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have evenOffset : (BitVec.ofInt 64 riscvFpNegDelta).toNat % 2 = 0 := by decide +kernel
    have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
    rw [calleeBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
      Nat.add_mod, evenOffset, evenBase]
  · intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.fpExecutable _ (by omega)

theorem Invocation.callee_aligned {base : Addr} (c : Invocation base) :
    (calleeBase base).toNat % 8 = 0 := by
  have offset : (BitVec.ofInt 64 riscvFpNegDelta).toNat % 8 = 0 := by decide +kernel
  rw [calleeBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
    Nat.add_mod, offset, c.baseAligned]

end Crypto.BlsG1Neg.RISCV64
