import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsAggregate.RISCVStart
import Proofs.BlsAggregate.RISCVReturn

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64.Linked (fragment_replay)

structure SerialResult (s out : CPU) : Prop where
  status : out.reg 10#5 = BlsAggregate.status (entries s)
  post : Post (layoutAt s) (output s) (entries s) s.mem out.mem
  pc : out.pc = s.reg 1#5
  stackRestored : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem finish (r : Resources s) (path : Walk s e t) (h : Exit s t) :
    Walk s (e ++ observations restore t) (execute restore t) ∧ SerialResult s (execute restore t) := by
  have fit : 3488+112 ≤ (layoutAt s).bytes := by change _ ≤ 3600;decide
  have v : (layoutAt s).savedArea.Valid := r.placed.good.extent _ _ fit
  have start : (layoutAt s).savedArea.base = s.reg 2#5 - 112#64 := by rw [r.placed.good.saved_eq];rfl
  have fits (j : Fin 13) : 8 * j.val + 8 ≤ (layoutAt s).savedArea.bytes := by
    change 8 * j.val + 8 ≤ 112
    have := j.isLt
    omega
  have saved (j : Fin 13) :
      t.mem.read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) = s.reg (frameSlot j.val).register := by
    have eq := word_of_same_cells _ v _ (fits j) h.result.savedEq
    rw [start] at eq
    rw [eq,savedMemory,(save_effect s).memory]
    exact writeWords_word _ _ _ _ _ j.isLt (by decide)
  have rt : Reached s t := path.stable
  have z := restore_effect s t h.stack r.link saved
  have addr : t.reg 2#5 + 864#64 = s.reg 2#5 - 112#64 := by
    rw [h.stack];change s.reg 2#5 - 976#64 + 864#64 = _;bv_omega
  have last : Walk t (observations restore t) (execute restore t) :=
    .scalar (rt.code r.toLoopResources) wrapper_sail_image
    (fragment_replay (off := 240) (ops := restore) (by decide +kernel) h.pc (rt.code r.toLoopResources).loaded
      (rt.grants r.toLoopResources) (reload_grants t (by
        intro j;rw [addr];exact rt.keeps_access _ (r.saveRead j))))
  exact ⟨path.append last,z.status.trans h.result.statusEq,by rw [z.memory];exact h.result.post,
    z.returns,z.stack,z.saved⟩

#print axioms finish

end Crypto.BlsAggregate.RISCV64
