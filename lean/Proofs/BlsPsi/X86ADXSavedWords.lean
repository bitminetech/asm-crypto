import Proofs.BlsPsi.X86ADXReturn
import Proofs.BlsPsi.X86ADXThroughMask

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView_read64 savedReg)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word frame_saved_memory pushedMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem saved_base (s : Cpu) : (saved s).base = savedBase s := by
  change s.regs.get .rsp-1864#64+1816#64 = _
  unfold savedBase
  bv_omega

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) (h : (saved c.cpu).Contains p) :
    (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1816+48 ≤ 1864; decide) p h

theorem return_words {base : Val} {c : Invocation base} {s : Cpu}
    (link : ∀ p, (incoming c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p)
    (persist : ∀ p, (saved c.cpu).Contains p → s.mem.read p = (capturedCPU c.cpu).mem.read p) :
    StackWords c.cpu s := by
  have cap : (capturedCPU c.cpu).mem = pushedMemory c.cpu 6 := (capture_effect c.cpu c.live).memory
  constructor
  · simp only [byteView_read64]
    apply read64_eq_of_cells _
    intro j
    exact congrArg (fun b => some (none,b)) (link _ (caller_region_contains_offset _ c.incomingValid j.val j.isLt))
  · intro i
    have orig := frame_saved_word .entry c.cpu i
    rw [frame_saved_memory,← cap,byteView_read64] at orig
    rw [byteView_read64]
    refine (read64_eq_of_cells _ (fun j => ?_)).trans orig
    let p := savedBase c.cpu+BitVec.ofNat 64 (savedOffset i)+BitVec.ofNat 64 j.val
    have here : (saved c.cpu).Contains p := by
      change (saved c.cpu).Contains (savedBase c.cpu+BitVec.ofNat 64 (savedOffset i)+BitVec.ofNat 64 j.val)
      rw [← saved_base,BitVec.add_assoc,← BitVec.ofNat_add]
      have valid : (saved c.cpu).Valid :=
        regionSlice_valid _ _ _ (frame_valid c) (by change 1816+48 ≤ 1864; decide)
      apply caller_region_contains_offset _ valid
      change 8 * (5 - i.val) + j.val < 48
      have := i.isLt
      have := j.isLt
      omega
    exact congrArg (fun b => some (none,b)) (persist p here)

end Crypto.BlsPsi.X86_64.ADX
