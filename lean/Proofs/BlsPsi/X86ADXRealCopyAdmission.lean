import Proofs.BlsPsi.X86ADXCoordinateGeometry
import Proofs.BlsPsi.X86ADXRealCopyPath

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem real_copy_rights {base : Val} {c : Invocation base} {s : Cpu} (y : Bool)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64) (live : s.ms = none) :
    CopyRights c.authority (execute (realSetup y) s) := by
  let t := execute (realSetup y) s
  have args := real_arguments y s live
  have targetEq : copiedRegion (dst t) 6 = realTemporary c.cpu := by
    rw [show dst t = _ from args.target,sp,realTemporary,scratch_shape]
    rfl
  have sourceEq : copiedRegion (src t) 6 = workReal c.cpu y := by
    rw [show src t = _ from args.source,sp,workReal,scratch_shape]
    cases y <;> rfl
  have targetValid : (realTemporary c.cpu).Valid :=
    regionSlice_valid _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide)
  have sourceEnd : (if y then 96 else 0)+48 ≤ 288 := by cases y <;> decide
  have sourceValid : (workReal c.cpu y).Valid := regionSlice_valid _ _ _ (scratch_valid c) sourceEnd
  have apart : (workReal c.cpu y).Disjoint (realTemporary c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by cases y <;> decide)
      (by change 192+48 ≤ 288; decide)
  refine ⟨targetEq.symm ▸ targetValid,sourceEq.symm ▸ sourceValid,?_,?_,?_⟩
  · rw [targetEq,sourceEq]
    exact fun p both => apart p both.symm
  · intro i fits
    rw [show src t = (workReal c.cpu y).base from congrArg Region.base sourceEq]
    have inside := caller_region_contains_offset _ sourceValid i fits
    exact c.readStack _ (work_inside c (regionSlice_inside _ _ _ (scratch_valid c) sourceEnd _ inside))
  · intro i fits
    rw [show dst t = (realTemporary c.cpu).base from congrArg Region.base targetEq]
    have inside := caller_region_contains_offset _ targetValid i fits
    exact c.writeStack _ (work_inside c (regionSlice_inside _ _ _ (scratch_valid c)
      (by change 192+48 ≤ 288; decide) _ inside))

end Crypto.BlsPsi.X86_64.ADX
