import Proofs.BlsG2Decode.ARMEntry
import Proofs.BlsG2Decode.Stack
import Proofs.BlsG2Uncompress.ARMInvocation

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)

def stack (s : State) := Core.arm.frame s.sp
def pointSlot (s : State) := Core.arm.slot s.sp .point
def flagSlot (s : State) := Core.arm.slot s.sp .flag
def savedSlot (s : State) := Core.arm.slot s.sp .saved

theorem stack_valid {s : State} (space : 3888 ≤ s.sp.toNat) : (stack s).Valid :=
  Core.arm.frame_valid s.sp space

theorem parser_stack {s t : State} (placed : t.sp = s.sp - 400#64) :
    BlsG2Uncompress.ARM64.frame t = Core.arm.slot s.sp .parser := by
  change Region.mk (t.sp - 1824#64) 1824 = _
  rw [placed]
  have base := Core.arm.parser_base s.sp
  simp only [Core.childSP, Core.incoming, BitVec.sub_zero] at base
  exact congrArg (fun p => Region.mk p 1824) base.symm

theorem parser_output {s t : State} (placed : t.sp = s.sp - 400#64) (arg : t.readReg64 .x1 = t.sp) :
    BlsG2Uncompress.ARM64.output t = pointSlot s := by
  unfold BlsG2Uncompress.ARM64.output
  rw [arg, placed]
  exact congrArg (fun p => Region.mk p 288) (Core.arm.point_base s.sp).symm

theorem saved_address (s : State) : (savedSlot s).base = s.sp - 96#64 :=
  Core.arm.saved_base s.sp

theorem parser_disjoint {s t : State} (valid : (stack s).Valid)
    (placed : t.sp = s.sp - 400#64) (arg : t.readReg64 .x1 = t.sp) :
    (BlsG2Uncompress.ARM64.frame t).Disjoint (BlsG2Uncompress.ARM64.output t) := by
  rw [parser_stack placed, parser_output placed arg]
  exact Core.arm.separate s.sp valid .parser .point (by decide)

#print axioms stack_valid
#print axioms parser_stack
#print axioms parser_output
#print axioms saved_address
#print axioms parser_disjoint

end Crypto.BlsG2Decode.ARM64
