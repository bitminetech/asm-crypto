import Proofs.BlsSkToPk.RISCVArgs
import Proofs.BlsSkToPk.Scalar
import Proofs.BlsSecretKey.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.BlsSecretKey.RISCV64 (path serial validKey)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsSecretKey.RISCV64 (validModulus)

def key (s : CPU) := digestAt s.mem (s.reg 10#5)
def secretOut (s : CPU) := execute (path (accepted (key s))) s

theorem secret_effect (s : CPU) (literal : validModulus s) :
    let t := secretOut s
    t.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ t.reg 10#5 = status (key s) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.mem = parsed s.mem (s.reg 10#5) (s.reg 11#5) := by
  have res := serial s literal (accepted (key s)) (accepted_iff _)
  exact ⟨res.returns,res.status.trans (accepted_status _).symm,res.saved 2 (by decide),
    res.saved 18 (by decide),res.memory⟩

end Crypto.BlsSkToPk.RISCV64
