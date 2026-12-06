import Proofs.AES128GCMAE.RISCVPathResources
import Proofs.AES128GCMAE.RISCVInitialMemory

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (CtrNativeRun)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)

theorem NativePath.add_wrapper {base : Addr} {call : Invocation base} {s out : CPU} {before events : List (List Access)}
    (path : NativePath call call.cpu before s) (part : Serial base s events out) :
    NativePath call call.cpu (before ++ events) out := by
  apply path.append
  have done := NativePath.wrapper part (call.permissions.preserved path.keeps_permission) (.done out)
  simpa only [List.append_nil] using done

theorem NativePath.add_cipher {base : Addr} {call : Invocation base} {s out : CPU} {before events : List (List Access)}
    (path : NativePath call call.cpu before s) (part : CtrNativeRun (aesBase base) s events out) :
    NativePath call call.cpu (before ++ events) out := by
  apply path.append
  have done := NativePath.aes part (call.permissions.preserved path.keeps_permission)
    (path.keeps_cipher call) (fun r => path.keeps_placement (call.cipherPlacement r)) (.done out)
  simpa only [List.append_nil] using done

def workingRegion (s : CPU) : Region := regionSlice (callStack s) 0 1488

theorem outside_work {base : Addr} (call : Invocation base) (p : Addr)
    (away : ¬(workingRegion call.cpu).Contains p) (off len : Nat) (fit : off + len ≤ 1488) :
    ¬(regionSlice (callStack call.cpu) off len).Contains p := by
  intro contained
  exact away (regionSlice_subset _ off len 0 1488 call.stackAccess.valid (by omega) fit
    (by change 0 + 1488 ≤ 1600; decide) p contained)

theorem outside_work_slot {base : Addr} (call : Invocation base) (p : Addr)
    (away : ¬(workingRegion call.cpu).Contains p) (off len : Nat) (fit : off + len ≤ 816) :
    ¬(workSlot call.cpu off len).Contains p := by
  rw [work_slot_position]
  exact outside_work call p away (672 + off) len (by omega)

end Crypto.AES128GCMAE.RISCV64
