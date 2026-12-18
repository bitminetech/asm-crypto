import Proofs.BlsHashToG2Point.X86Exit

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.X86_64.SHA (stablePlatform)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory savedOffset savedBase pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)

theorem Exit.saved_word (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a) (i : Fin 6) :
    s.mem.readSize .q (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8*(5 - i.val))) =
      a.regs.get (savedReg i) := by
  have saved := h.saved
  rw [p.capture.memory] at saved
  have small := p.inputs.room.narrow (by decide : 56 ≤ 2808)
  have addr : s.regs.get .rsp + 8#64 = savedBase a := by
    rw [h.stack,p.topEq]
    unfold savedBase savedAt
    bv_omega
  rw [addr]
  refine Eq.trans (b := (pushedMemory a 6).readSize .q (savedBase a + BitVec.ofNat 64 (8 * (5 - i.val)))) ?_ ?_
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply saved
    have start : savedBase a = (stackRegion (a.regs.get .rsp) 56).base + BitVec.ofNat 64 8 := by
      unfold savedBase stackRegion
      dsimp
      bv_omega
    rw [start,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ small.stack _ (by
      change 8 + (8*(5 - i.val)+j.val) < 56
      omega)
  · rw [← frame_saved_memory .entry]
    exact frame_saved_word .entry a i

#print axioms Exit.saved_word

end Crypto.BlsHashToG2Point.X86_64.Stages
