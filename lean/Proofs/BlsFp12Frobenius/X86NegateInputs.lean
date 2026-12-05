import Proofs.BlsFp12Frobenius.X86Negate
import Proofs.BlsFp12Frobenius.X86Context

namespace Crypto.BlsFp12Frobenius.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem negate_args {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (pc : s.rip = negateSite base) (live : s.ms = none)
    (src : s.regs.get .rsi = laneAddr (input c.cpu) i + 48#64)
    (dst : s.regs.get .rdi = scratch c.cpu + 48#64) (sp : s.regs.get .rsp = scratch c.cpu - 8#64)
    (resume : s.mem.readSize .q (s.regs.get .rsp) = base + 159#64)
    (placed : loaded BlsFpNeg.x86Instructions (negateSite base) s)
    (stable : TablesStable base c.cpu.mem s.mem)
    (valid : (BlsFpNeg.X86_64.memoryWords s (s.regs.get .rsi)).value < BlsFpNeg.modulus) :
    NegateReady base c.cpu s i c.authority := by
  have link := callee_link sp
  have linkFit : (BlsFp2Mul.X86_64.linkRegion s).Valid := by
    rw [link]
    exact slice_valid _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide)
  let inputLane := fp2Region (laneAddr (input c.cpu) i)
  let inputHi := slice inputLane 48 48
  let tempHi := slice (temporary c.cpu) 48 48
  have inputFit : inputLane.Valid := lane_valid c.inputValid i
  have upperFit : inputHi.Valid := slice_valid _ 48 48 inputFit (by change 96 ≤ 96; decide) (by decide)
  have tempFit : tempHi.Valid := slice_valid _ 48 48 (temporary_valid c) (by change 96 ≤ 96; decide) (by decide)
  have atInput : BlsFpNeg.X86_64.inputAddr s = inputHi.base := src
  have atOutput : BlsFpNeg.X86_64.resultAddr s = tempHi.base := by
    change s.regs.get .rdi = (temporary c.cpu).base + 48#64
    rw [dst, temporary_base]
  refine ⟨pc, live, src, dst, sp, resume, c.negReturn, ⟨?_, ?_, ?_, ?_, ?_⟩, placed,
    TablesStable.modulusValue c stable, valid⟩
  · intro j fits
    exact (c.executeImage .negate).code j fits
  · intro j fits
    rw [atInput]
    apply c.inputRead
    apply lane_inside c.inputValid i
    apply slice_inside inputLane 48 48 inputFit (by change 96 ≤ 96; decide) (by decide)
    exact caller_region_contains_offset _ upperFit j fits
  · intro j fits
    rw [← pool_matches]
    exact c.tableRead .pool _ (caller_region_contains_offset _ (c.tableValid .pool) _ (by change j < 56; omega))
  · intro j fits
    rw [atOutput]
    apply c.stackWrite
    apply temporary_inside c
    apply slice_inside _ 48 48 (temporary_valid c) (by change 96 ≤ 96; decide) (by decide)
    exact caller_region_contains_offset _ tempFit j fits
  · intro j fits
    apply c.stackRead
    apply child_inside c
    have slot := caller_region_contains_offset _ linkFit j fits
    have kind : (BlsFp2Mul.X86_64.linkRegion s).Contains (BlsFpNeg.X86_64.stackAddr s + BitVec.ofNat 64 j) := slot
    rw [link] at kind
    exact slice_inside _ 312 8 (child_valid c) (by change 320 ≤ 320; decide) (by decide) _ kind

end Crypto.BlsFp12Frobenius.X86_64
