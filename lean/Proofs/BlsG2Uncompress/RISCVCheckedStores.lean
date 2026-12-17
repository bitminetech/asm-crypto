import Proofs.BlsG2Uncompress.RISCVCheckedFragments
import Proofs.BlsG2Uncompress.RISCVZero
import Proofs.BlsG2Uncompress.RISCVStoreOne
import Proofs.BlsG2Uncompress.RISCVFiniteInput
import Proofs.BlsG2Uncompress.RISCVOutputCopy
import Proofs.BlsG2Uncompress.RISCVStatusBranch
import Proofs.BlsG2Uncompress.RISCVReturn
import Proofs.BlsG2Uncompress.RISCVSignBranch

set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.BlsG1Uncompress.RISCV64 (zeroCycle)

def zeroOffset : ZeroSite → Nat
  | .infinityX => 0xce
  | .infinityYZ => 0x104
  | .finiteZ => 0x1aa

theorem one_checked (site : OneSite) : checkFragment site.offset site.code = true := by
  cases site <;> decide +kernel

theorem zero_checked (site : ZeroSite) :
    checkFragment (zeroOffset site) (zeroSetup site ++ zeroCycle) = true := by
  cases site <;> decide +kernel

theorem input_checked : checkFragment 0x118 encodingCopy = true := by decide +kernel

theorem mask_checked : checkFragment 0x132 clearFlags = true := by decide +kernel

theorem output_checked : checkFragment 0x1bc outputCopy = true := by decide +kernel

theorem sign_checked : checkFragment 0x1d6 signDecision = true := by decide +kernel

def StatusSite.offset : StatusSite → Nat
  | .parseHigh => 0x146
  | .parseLow => 0x150
  | .sqrt => 0x17c

theorem status_checked (site : StatusSite) : checkFragment site.offset [site.branch] = true := by
  cases site <;> decide +kernel

def returnOffset (ok : Bool) : Nat := if ok then 0x1ec else 0x20e

theorem return_checked (ok : Bool) : checkFragment (returnOffset ok) (finish ok) = true := by
  cases ok <;> decide +kernel

#print axioms one_checked
#print axioms zero_checked
#print axioms input_checked
#print axioms mask_checked
#print axioms output_checked
#print axioms sign_checked
#print axioms status_checked
#print axioms return_checked

end Crypto.BlsG2Uncompress.RISCV64
