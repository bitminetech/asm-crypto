import Proofs.BlsG2Uncompress.X86CheckedFragments
import Proofs.BlsG2Uncompress.X86Zero
import Proofs.BlsG2Uncompress.X86StoreOne
import Proofs.BlsG2Uncompress.X86FiniteInput
import Proofs.BlsG2Uncompress.X86OutputCopy
import Proofs.BlsG2Uncompress.X86SignBranch
import Proofs.BlsG2Uncompress.X86Arguments

set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG2Uncompress.X86_64

def zeroOffset : ZeroSite → Nat
  | .infinityX => 0xc1
  | .infinityYZ => 0x12a
  | .finiteZ => 0x356

theorem one_checked (adx : Bool) (site : OneSite) : checkFragment adx site.offset site.code = true := by
  cases adx <;> cases site <;> decide +kernel

theorem zero_checked (adx : Bool) (site : ZeroSite) :
    checkFragment adx (zeroOffset site) (zeroCode site) = true := by
  cases adx <;> cases site <;> decide +kernel

theorem input_checked (adx : Bool) : checkFragment adx 0x1b6 encodingCopy = true := by
  cases adx <;> decide +kernel

theorem mask_checked (adx : Bool) : checkFragment adx 0x269 [clearFlags] = true := by
  cases adx <;> decide +kernel

theorem output_checked (adx : Bool) : checkFragment adx 0x38a outputCopy = true := by
  cases adx <;> decide +kernel

theorem sign_checked (adx : Bool) :
    checkFragment adx 0x58a (signPrepare ++ [signCompare, signBranch]) = true := by
  cases adx <;> decide +kernel

theorem arguments_checked (adx : Bool) (site : CallSite) : checkFragment adx site.start site.arguments = true := by
  cases adx <;> cases site <;> decide +kernel

#print axioms one_checked
#print axioms zero_checked
#print axioms input_checked
#print axioms mask_checked
#print axioms output_checked
#print axioms sign_checked
#print axioms arguments_checked

end Crypto.BlsG2Uncompress.X86_64
