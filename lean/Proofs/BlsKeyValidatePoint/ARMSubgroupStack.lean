import Proofs.BlsKeyValidatePoint.ARMStack
import Proofs.BlsKeyValidatePoint.ARMSubgroupBridge
import Proofs.BlsKeyValidatePoint.ARMSubgroupResult

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

open Crypto.BlsG1InSubgroup.ARM64 (fullStack originalPoint resultRegion)

structure SubgroupStack (s : State) : Prop where
  valid : (fullStack s).Valid
  pointValid : (originalPoint s).Valid
  flagValid : (resultRegion s).Valid
  pointApart : (fullStack s).Disjoint (originalPoint s)
  flagApart : (resultRegion s).Disjoint (fullStack s)
  read : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  pointRead : ∀ p, (originalPoint s).Contains p → s.mem.canRead p 1 = true
  flagWrite : s.mem.canWrite (s.readReg64 .x1) 8 = true

theorem subgroup_stack_rights {base : Address} {s t : State} {events}
    (path : LinkedExecution (imageAt base) s events t)
    (valid : (stack s).Valid) (placed : t.sp = s.sp - 256#64)
    (source : t.readReg64 .x0 = t.sp) (dest : t.readReg64 .x1 = t.sp + 144#64)
    (read : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true) :
    SubgroupStack t := by
  have child := subgroup_stack placed
  have point := subgroup_point placed source
  have flag := subgroup_flag placed dest
  have childValid : (fullStack t).Valid := child.symm ▸
    regionSlice_valid _ _ _ valid (by change 0 + 2384 ≤ 2640; decide)
  have pointValid : (originalPoint t).Valid := point.symm ▸
    regionSlice_valid _ _ _ valid (by change 2384 + 144 ≤ 2640; decide)
  have flagValid : (resultRegion t).Valid := flag.symm ▸
    regionSlice_valid _ _ _ valid (by change 2528 + 8 ≤ 2640; decide)
  have childIn (p : Address) (held : (fullStack t).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ valid (by change 0 + 2384 ≤ 2640; decide) p (child ▸ held)
  have pointIn (p : Address) (held : (originalPoint t).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ valid (by change 2384 + 144 ≤ 2640; decide) p (point ▸ held)
  have flagIn (p : Address) (held : (resultRegion t).Contains p) : (stack s).Contains p :=
    regionSlice_inside _ _ _ valid (by change 2528 + 8 ≤ 2640; decide) p (flag ▸ held)
  obtain ⟨apartPoint, apartFlag, _⟩ := subgroup_disjoint valid placed source dest
  refine ⟨childValid, pointValid, flagValid, apartPoint, (fun p both => apartFlag p both.symm), ?_, ?_, ?_, ?_⟩
  · exact fun p held => keeps_read path _ _ (read p (childIn p held))
  · exact fun p held => keeps_write path _ _ (write p (childIn p held))
  · exact fun p held => keeps_read path _ _ (read p (pointIn p held))
  · have grant := caller_region_write t.mem (resultRegion t) flagValid
      (fun p held => keeps_write path _ _ (write p (flagIn p held))) 0 8 (by change 8 ≤ 8; decide)
    simpa [resultRegion] using grant

end Crypto.BlsKeyValidatePoint.ARM64
