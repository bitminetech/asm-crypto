import Proofs.BlsFpSqrt.X86StandardSquareEntry
import Proofs.BlsFpPow.X86StandardChildAuthority
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (read64_write64)

def mulScratch (s : Cpu) : Region := regionSlice (frame s) 880 56
def mulFrame (s : Cpu) : Region := regionSlice (frame s) 880 64

theorem square_slot {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.BlsFpMul.X86_64.StandardCall.linkRegion (squareEntry fast base s) = innerReturn c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.linkRegion
  rw [(square_entry p).stack, ← inner_address]
  rfl

theorem square_result_region {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (squareEntry fast base s) = squareArea c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.resultRegion
  rw [(square_entry p).output]
  rfl

theorem square_left {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.BlsFpMul.X86_64.StandardCall.leftRegion (squareEntry fast base s) = candidateArea c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.leftRegion
  rw [(square_entry p).left]
  rfl

theorem square_right {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.BlsFpMul.X86_64.StandardCall.rightRegion (squareEntry fast base s) = candidateArea c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.rightRegion
  rw [(square_entry p).right]
  rfl

theorem square_scratch {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (squareEntry fast base s) = mulScratch c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion Crypto.BlsFpMul.X86_64.StandardCall.savedBase
  rw [(square_entry p).stack]
  change Region.mk (c.cpu.regs.get .rsp - 160#64 - 56#64) 56 = Region.mk (c.cpu.regs.get .rsp - 1096#64 + 880#64) 56
  congr 1
  bv_omega

theorem square_frame {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    Crypto.BlsFpMul.X86_64.StandardCall.stackRegion (squareEntry fast base s) = mulFrame c.cpu := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.stackRegion Crypto.BlsFpMul.X86_64.StandardCall.savedBase
  rw [(square_entry p).stack]
  change Region.mk (c.cpu.regs.get .rsp - 160#64 - 56#64) 64 = Region.mk (c.cpu.regs.get .rsp - 1096#64 + 880#64) 64
  congr 1
  bv_omega

theorem square_return {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s) :
    (squareEntry fast base s).mem.readSize .q ((squareEntry fast base s).regs.get .rsp) = base + 57#64 := by
  have atSlot : (squareEntry fast base s).regs.get .rsp = (innerReturn c.cpu).base := by
    rw [(square_entry p).stack, inner_address]
  rw [(square_entry p).memory, atSlot, read64_write64]

theorem square_entry_unchanged {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (p : Powered c s)
    (a : Val) (away : ¬(innerReturn c.cpu).Contains a) :
    (squareEntry fast base s).mem.read a = s.mem.read a := by
  rw [(square_entry p).memory]
  exact store64_outside _ _ _ _ (caller_outside_delta _ (inner_valid c) a away)
end Crypto.BlsFpSqrt.X86_64.Standard
