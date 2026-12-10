import Proofs.BlsFpInverse.ARMStandardInvocation
import Proofs.Poly1305.ARM64Replay

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256.ARM64 (frameMem enteredState)

def poweredEntry (s : State) : State := execute powerCall (prepared s)

structure PowerEntry (s out : State) (base : Address) : Prop where
  pc : out.pc = powAt base
  link : out.readReg64 .lr = base + 48#64
  stack : out.sp = s.sp - 96#64
  output : out.readReg64 .x2 = (outputArea s).base
  input : out.readReg64 .x0 = (inputArea s).base
  exponent : out.readReg64 .x1 = exponentAt base
  memory : out.mem = frameMem s 96#64
  live : out.status = s.status

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem power_entry (s : State) {base : Address} (pc : s.pc = base) :
    PowerEntry s (poweredEntry s) base := by
  constructor <;> rw [poweredEntry, powerCall, call_state] <;>
    simp (config := {decide := true}) only [prepared, enteredState, reg_write_gpr, reg_write_sp,
      reg_set_pc, reg_set_mem, pc_set_pc, mem_set_pc, mem_write_gpr, mem_write_sp, sp_set_pc, sp_write_gpr,
      sp_write_sp, status_set_pc, status_write_reg64, inputArea, outputArea,
      pc, powAt, arm64CallSite, BitVec.add_assoc]
  all_goals rfl

end Crypto.BlsFpInverse.ARM64.Standard
