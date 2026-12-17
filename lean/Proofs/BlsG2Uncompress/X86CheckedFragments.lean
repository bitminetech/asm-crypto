import Proofs.BlsG2Uncompress.X86InfinityScan
import Proofs.BlsG2Uncompress.X86StatusBranch
import Proofs.BlsG2Uncompress.X86Return
import Proofs.BlsG1Uncompress.X86HalfwordReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.BlsG1Uncompress.X86_64 (checkFragmentIn scanHalfword)

abbrev checkFragment (adx : Bool) := checkFragmentIn (instructions adx)

theorem capture_checked (adx : Bool) : checkFragment adx 0 capture = true := by
  cases adx <;> decide +kernel

theorem header_checked (adx : Bool) : checkFragment adx 0x17 [readHeader] = true := by
  cases adx <;> decide +kernel

theorem header_branch_checked (adx : Bool) (test : HeaderTest) :
    checkFragment adx test.offset [test.check, test.branch] = true := by
  cases adx <;> cases test <;> decide +kernel

def scanPrefix := tailScan.take 1
def scanSuffix := tailScan.drop 2

theorem scan_partition : tailScan = scanPrefix ++ [scanHalfword] ++ scanSuffix := by
  decide +kernel

theorem scan_prefix_checked (adx : Bool) : checkFragment adx 0x42 scanPrefix = true := by
  cases adx <;> decide +kernel

theorem scan_halfword_checked (adx : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt Crypto.BlsG1Uncompress.X86_64.decodeChunk
      (instructions adx) 0x46 = some scanHalfword := by
  cases adx <;> decide +kernel

theorem scan_suffix_checked (adx : Bool) : checkFragment adx 0x4a scanSuffix = true := by
  cases adx <;> decide +kernel

theorem status_branch_checked (adx : Bool) (site : StatusSite) :
    checkFragment adx site.offset [statusTest, site.branch] = true := by
  cases adx <;> cases site <;> decide +kernel

def infinityJump : Instr := ⟨.jmp (.rel 0x3f6), 5⟩

theorem infinity_jump_checked (adx : Bool) : checkFragment adx 0x1b1 [infinityJump] = true := by
  cases adx <;> decide +kernel

def returnOffset (ok : Bool) : Nat := if ok then 0x5ac else 0x5c3

theorem return_checked (adx ok : Bool) :
    checkFragment adx (returnOffset ok) (ReturnLane ok) = true := by
  cases adx <;> cases ok <;> decide +kernel

#print axioms capture_checked
#print axioms header_checked
#print axioms header_branch_checked
#print axioms scan_partition
#print axioms scan_prefix_checked
#print axioms scan_halfword_checked
#print axioms scan_suffix_checked
#print axioms status_branch_checked
#print axioms infinity_jump_checked
#print axioms return_checked

end Crypto.BlsG2Uncompress.X86_64
