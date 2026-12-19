import Proofs.BlsSkToPk.RISCVSecret
import Proofs.BlsSign.Scalar
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Crypto.BlsSign.RISCV64

open Crypto.BlsSecretKey.RISCV64 (path serial validKey)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsSecretKey.RISCV64 (validModulus)

open Crypto.BlsSkToPk (accepted accepted_iff accepted_status status parsed)
open Crypto.BlsSkToPk.RISCV64 (key secretOut)

theorem secret_effect (s : CPU) (literal : validModulus s) :
    let t := secretOut s
    t.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ t.reg 10#5 = BlsSkToPk.status (key s) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 ∧
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 ∧
    t.mem = BlsSkToPk.parsed s.mem (s.reg 10#5) (s.reg 11#5) := by
  have res := serial s literal (accepted (key s)) (accepted_iff _)
  have platform (b : Bool) (r : BitVec 5) (p : r = 3#5 ∨ r = 4#5) :
      (execute (path b) s).reg r = s.reg r := by
    apply Crypto.BlsSecretKey.RISCV64.keeps
    rcases p with rfl|rfl <;> cases b <;> decide +kernel
  exact ⟨res.returns,res.status.trans (accepted_status _).symm,res.saved 2 (by decide),
    res.saved 18 (by decide),res.saved 19 (by decide),res.saved 20 (by decide),
    platform _ _ (.inl rfl),platform _ _ (.inr rfl),res.memory⟩

#print axioms secret_effect

end Crypto.BlsSign.RISCV64
