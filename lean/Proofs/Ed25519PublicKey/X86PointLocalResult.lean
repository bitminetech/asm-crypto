import Proofs.Ed25519PublicKey.X86PointDoubling

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link return_run)

abbrev PointReturnCanonical (op : PointOperation) (s : Cpu) :=
  canonical ((pointWorked op s).mem.readSize .q ((pointWorked op s).regs.get .rsp + pointOwnFrame op + 48#64)) = true

theorem pointReturned_memory (op : PointOperation) (s : Cpu) (running : (pointWorked op s).ms = none)
    (target : PointReturnCanonical op s) : (pointReturned op s).mem = (pointWorked op s).mem := by
  unfold pointReturned pointReturnCode
  rw [return_run _ _ _ running target]
  exact (restored_stack_and_link _ _ _).2.2

private theorem points_agree {s t : Cpu} (p : Val) (same : s.mem = t.mem) :
    pointAt s p = pointAt t p := by
  unfold pointAt fieldAt Crypto.X25519.Add.X86_64.memoryWords
  rw [same]

attribute [local irreducible] pointReturned pointWorked checkedAddition checkedDoubling

set_option maxHeartbeats 3500000 in
theorem pointAdded_result {base authority s} (place : PointCorePlacement .addition base authority s)
    (operand : PointDataPlacement .addition s)
    (slots : PointSlots .addition (pointOperands .addition s)) (constant : CoefficientReads .addition s)
    (running : (pointWorked .addition s).ms = none) (ret : PointReturnCanonical .addition s) :
    (pointAt (pointReturned .addition s) ((pointOperands .addition s).regs.get .rbx)).point =
      Crypto.Ed25519.PublicKey.add
        (stackPoint (pointOperands .addition s) 0).point
        (stackPoint (pointOperands .addition s) 128).point := by
  rw [points_agree _ (pointReturned_memory .addition s running ret)]
  exact (checkedAddition place operand slots constant).result

set_option maxHeartbeats 3500000 in
theorem pointDoubled_result {base authority s} (place : PointCorePlacement .doubling base authority s)
    (operand : PointDataPlacement .doubling s)
    (slots : PointSlots .doubling (pointOperands .doubling s)) (constant : CoefficientReads .doubling s)
    (running : (pointWorked .doubling s).ms = none) (ret : PointReturnCanonical .doubling s) :
    (pointAt (pointReturned .doubling s) ((pointOperands .doubling s).regs.get .rbx)).point =
      Crypto.Ed25519.PublicKey.double (stackPoint (pointOperands .doubling s) 0).point := by
  rw [points_agree _ (pointReturned_memory .doubling s running ret)]
  exact (checkedDoubling place operand slots constant).result

end Crypto.Ed25519.PublicKey.X86_64
