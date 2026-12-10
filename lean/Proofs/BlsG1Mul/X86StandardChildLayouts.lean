import Proofs.BlsG1Mul.X86ChildGeometry
import Proofs.BlsG1Mul.X86StandardChildSites

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace addStack doubleStack callSlot)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem child_layouts (base : Val) (s : Cpu) (live : s.ms = none) :
    Crypto.BlsG1Double.Standard.X86_64.stackRegion (doubleEntry base s) = doubleStack (s.regs.get .rsp) ∧
    Crypto.BlsG1Double.Standard.X86_64.linkRegion (doubleEntry base s) = callSlot (s.regs.get .rsp) ∧
    (Crypto.BlsG1Double.Standard.X86_64.layout (doubleEntry base s)).source = s.regs.get .rsp ∧
    (Crypto.BlsG1Double.Standard.X86_64.layout (doubleEntry base s)).destination = s.regs.get .rsp+288#64 ∧
    Crypto.BlsG1Add.Standard.X86_64.stackRegion (addEntry base s) = addStack (s.regs.get .rsp) ∧
    Crypto.BlsG1Add.Standard.X86_64.linkRegion (addEntry base s) = callSlot (s.regs.get .rsp) ∧
    (Crypto.BlsG1Add.X86_64.layout (addEntry base s)).first = s.regs.get .rsp+288#64 ∧
    (Crypto.BlsG1Add.X86_64.layout (addEntry base s)).second = s.regs.get .rsp+144#64 ∧
    (Crypto.BlsG1Add.X86_64.layout (addEntry base s)).destination = s.regs.get .rsp := by
  have d := double_args_effect s live
  have a := add_args_effect s live
  simp only [doubleEntry,addEntry,called,Crypto.BlsG1Double.Standard.X86_64.stackRegion,Crypto.BlsG1Double.Standard.X86_64.linkRegion,Crypto.BlsG1Double.Standard.X86_64.layout,
    Crypto.BlsG1Add.Standard.X86_64.stackRegion,Crypto.BlsG1Add.Standard.X86_64.linkRegion,Crypto.BlsG1Add.X86_64.layout]
  simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,d.stack,d.source,d.destination,
    a.stack,a.left,a.right,a.destination,doubleStack,addStack,callSlot]
  all_goals congr 1 <;> bv_omega

#print axioms child_layouts
end Crypto.BlsG1Mul.Standard.X86_64
