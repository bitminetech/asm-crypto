import Proofs.BlsG1Mul.X86ADXChildLayouts

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace workspace_regions_inside)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem double_exclusive_inside (base : Val) (s : Cpu) (live : s.ms = none)
    (valid : (childWorkspace (s.regs.get .rsp)).Valid) (p : Val)
    (exclusive : (Crypto.BlsG1Double.Standard.X86_64.ADX.scopeAt (doubleBase base) (doubleEntry base s)).exclusive p) :
    (childWorkspace (s.regs.get .rsp)).Contains p := by
  have shape := child_layouts base s live
  have inside := workspace_regions_inside (s.regs.get .rsp) valid
  change (Crypto.BlsG1Double.pointRegion (Crypto.BlsG1Double.Standard.X86_64.ADX.layout (doubleEntry base s)).destination).Contains p ∨
    (Crypto.BlsG1Double.Standard.X86_64.ADX.stackRegion (doubleEntry base s)).Contains p at exclusive
  rw [shape.2.2.2.1,shape.1] at exclusive
  exact exclusive.elim (inside.2.2.2.2.2 p) (inside.2.1 p)

theorem add_exclusive_inside (base : Val) (s : Cpu) (live : s.ms = none)
    (valid : (childWorkspace (s.regs.get .rsp)).Valid) (p : Val)
    (exclusive : (Crypto.BlsG1Add.Standard.X86_64.ADX.scopeAt (addBase base) (addEntry base s)).exclusive p) :
    (childWorkspace (s.regs.get .rsp)).Contains p := by
  have shape := child_layouts base s live
  have inside := workspace_regions_inside (s.regs.get .rsp) valid
  change (Crypto.BlsG1Double.pointRegion (Crypto.BlsG1Add.X86_64.layout (addEntry base s)).destination).Contains p ∨
    (Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion (addEntry base s)).Contains p at exclusive
  rw [shape.2.2.2.2.2.2.2.2,shape.2.2.2.2.1] at exclusive
  exact exclusive.elim (inside.2.2.2.1 p) (inside.1 p)

#print axioms double_exclusive_inside
#print axioms add_exclusive_inside
end Crypto.BlsG1Mul.Standard.X86_64.ADX
