import Proofs.BlsSimpleSwu.ARMInvocation
import Proofs.BlsSimpleSwu.ARMDispatch

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)

def workingStack (s : State) : Address := s.sp - 976#64

def childArea (s : State) (bytes : Nat) : Region := regionSlice (frame s) (1456 - bytes) bytes

def scratch (s : State) (off len : Nat) : Region := regionSlice (frame s) (1456 + off) len

theorem work_base (s : State) : (workArea s).base = workingStack s := by
  rw [workArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem scratch_base (s : State) (off len : Nat) :
    (scratch s off len).base = workingStack s + BitVec.ofNat 64 off := by
  change (frame s).base + BitVec.ofNat 64 (1456 + off) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 off) (work_base s)

theorem child_base (s : State) (n : Nat) (bound : n ≤ 1456) :
    (childArea s n).base = workingStack s - BitVec.ofNat 64 n := by
  change (frame s).base + BitVec.ofNat 64 (1456 - n) = _
  rw [← work_base]
  change _ = (frame s).base + BitVec.ofNat 64 1456 - _
  have split := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel bound)
  rw [BitVec.ofNat_add] at split
  rw [← split, ← BitVec.add_assoc, BitVec.add_sub_cancel]

#print axioms work_base
#print axioms scratch_base
#print axioms child_base

end Crypto.BlsSimpleSwu.ARM64
