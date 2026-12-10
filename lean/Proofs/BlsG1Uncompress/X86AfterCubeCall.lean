import Proofs.BlsG1Uncompress.X86AfterCube

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def afterCubeTarget (base : Val) (site : AfterCubeSite) : Val :=
  base + BitVec.ofInt 64 site.site.delta

theorem after_cube_call_effect {base : Val} (s : Cpu) (site : AfterCubeSite)
    (pc : s.rip = base + BitVec.ofNat 64 site.site.offset) (live : s.ms = none)
    (target : canonical (afterCubeTarget base site) = true) :
    step site.call s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site.site.offset + 5))
      rip := afterCubeTarget base site } := by
  have resume : s.rip + 5#64 = base + BitVec.ofNat 64 (site.site.offset + 5) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (site.site.delta - site.site.offset - 5) = afterCubeTarget base site := by
    rw [resume]
    cases site <;> simp only [AfterCubeSite.site, CallSite.offset, CallSite.delta, afterCubeTarget,
      x86AddDelta, x86SqrtDelta, x86SignBitDelta, BitVec.add_assoc] <;> bv_omega
  unfold AfterCubeSite.call CallSite.call
  rw [step_call_rel _ live (by rw [dest]; exact target), dest, resume]
  rfl

def callPush (s : Cpu) : List DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

private theorem observe_push (s : Cpu) (site : AfterCubeSite) :
    Crypto.BlsFpNeg.X86_64.localAccesses s site.call = some (callPush s) := by
  cases site <;> rfl

theorem baseline_after_cube_call {base : Val} {rights : Authority} (s : Cpu) (site : AfterCubeSite)
    (pc : s.rip = base + BitVec.ofNat 64 site.site.offset)
    (image : loaded x86Instructions base s) (live : s.ms = none)
    (authority : PermittedAccesses rights s site.call (callPush s)) :
    LinkedReplay (wrapperFamily base) rights s [(s.rip, site.call, callPush s)] (step site.call s) := by
  have fit : site.site.offset < 2^64 := by cases site <;> decide +kernel
  have fetch := fetch_loaded image pc fit (after_cube_call_decodes site).1
  exact .step (family := wrapperFamily base) (r := ()) live fetch (.call _) (observe_push s site) authority (.nil _)

theorem adx_after_cube_call {base : Val} {rights : Authority} (s : Cpu) (site : AfterCubeSite)
    (pc : s.rip = base + BitVec.ofNat 64 site.site.offset)
    (image : loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s) (live : s.ms = none)
    (authority : PermittedAccesses rights s site.call (callPush s)) :
    LinkedReplay (adxWrapperFamily base) rights s [(s.rip, site.call, callPush s)] (step site.call s) := by
  have fit : site.site.offset < 2^64 := by cases site <;> decide +kernel
  have fetch := fetch_loaded image pc fit (after_cube_call_decodes site).2
  exact .step (family := adxWrapperFamily base) (r := ()) live fetch (.call _) (observe_push s site) authority (.nil _)

end Crypto.BlsG1Uncompress.X86_64
