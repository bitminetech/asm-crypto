import Proofs.BlsG1Mul.X86BoundaryFrame
import Proofs.BlsG1Mul.X86ChildMemory

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory frame_saved_outside frame_saved_memory)

set_option maxRecDepth 5000
def callerOwned (s : Cpu) : Region := ⟨s.regs.get .rsp-1880#64,1880⟩
def stackAndLink (s : Cpu) : Region := ⟨s.regs.get .rsp-1880#64,1888⟩

theorem work_slice (s : Cpu) : childWorkspace (activeStack s) = slice (callerOwned s) 0 1824 := by
  unfold childWorkspace activeStack slice callerOwned
  congr 1
  bv_omega

theorem saved_slice (s : Cpu) : entrySaved s = slice (callerOwned s) 1832 48 := by
  unfold entrySaved savedBase slice callerOwned
  congr 1
  bv_omega

theorem owned_slice (s : Cpu) : callerOwned s = slice (stackAndLink s) 0 1880 := by
  simp [slice,callerOwned,stackAndLink]

theorem link_slice (s : Cpu) : entryLink s = slice (stackAndLink s) 1880 8 := by
  unfold entryLink slice stackAndLink
  congr 1
  bv_omega

theorem work_inside_owned (s : Cpu) (valid : (callerOwned s).Valid) (p : Val)
    (hit : (childWorkspace (activeStack s)).Contains p) : (callerOwned s).Contains p := by
  rw [work_slice] at hit
  exact slice_inside _ _ _ valid (by decide : 0+1824 ≤ 1880) (by decide) _ hit

theorem saved_inside_owned (s : Cpu) (valid : (callerOwned s).Valid) (p : Val)
    (hit : (entrySaved s).Contains p) : (callerOwned s).Contains p := by
  rw [saved_slice] at hit
  exact slice_inside _ _ _ valid (by decide : 1832+48 ≤ 1880) (by decide) _ hit

theorem saved_work_disjoint (s : Cpu) (valid : (callerOwned s).Valid) :
    (entrySaved s).Disjoint (childWorkspace (activeStack s)) := by
  rw [saved_slice,work_slice]
  exact fun p hit => slices_disjoint _ 0 1824 1832 48 valid (by decide) (by decide : 1832+48 ≤ 1880)
    (by decide) (by decide) p hit.symm

theorem link_owned_disjoint (s : Cpu) (valid : (stackAndLink s).Valid) :
    (callerOwned s).Disjoint (entryLink s) := by
  rw [owned_slice,link_slice]
  exact slices_disjoint _ 0 1880 1880 8 valid (by decide) (by decide : 1880+8 ≤ 1888) (by decide) (by decide)

theorem capture_frame (s : Cpu) (live : s.ms = none) (valid : (entrySaved s).Valid)
    (p : Val) (away : ¬(entrySaved s).Contains p) :
    (byteView (Crypto.ChaCha20.X86_64.execute capture s).mem).cells p = (byteView s.mem).cells p := by
  have enough := caller_outside_delta _ valid p away
  change 48 ≤ (p-(savedBase s)).toNat at enough
  have same := frame_saved_outside .entry s p enough
  rw [frame_saved_memory] at same
  simp only [byteView,Arm64.Memory.ofFn,(capture_effect s live).memory,same]

#print axioms saved_work_disjoint
#print axioms link_owned_disjoint
#print axioms capture_frame
end Crypto.BlsG1Mul.Standard.X86_64
