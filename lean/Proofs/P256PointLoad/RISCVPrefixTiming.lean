import Proofs.P256PointLoad.RISCVTrace
import Proofs.P256PointLoad.RISCVParsing

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute dataEvents checkFragment)

set_option maxRecDepth 19500
set_option maxHeartbeats 9000000

theorem start_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    startTrace a.cpu = startTrace b.cpu := by
  have checked : checkFragment frameImage 0 (enter ++ setup ++ testTag) = true := by decide +kernel
  apply observations_public checked (a.entry.trans b.entry.symm)
  rw [prologue_events, prologue_events, same.stack]
  exact congrArg (fun x => _ ++ [Crypto.RISCV64.Access.read x .byte]) same.input

theorem check_public {s t : CPU} (same : PublicAddresses s t) (second : Bool) :
    coordinateTrace second s = coordinateTrace second t := by
  apply observations_public (coordinate_checked second) same.pc
  rw [checked_coordinate_reads, checked_coordinate_reads]
  exact congrArg₂ List.append (congrArg (fun p => coordinateReads p (inputOffset second)) same.input)
    (congrArg modulusReads same.constants)

theorem store_public {s t : CPU} (same : PublicAddresses s t) (second : Bool) :
    storeTrace second s = storeTrace second t := by
  have checked : checkFragment frameImage (storeOffset second) (storeAt second) = true :=
    by cases second <;> decide +kernel
  apply observations_public checked same.pc
  rw [store_events, store_events, same.stack]

theorem leave_public {s t : CPU} (same : PublicAddresses s t) : leaveTrace s = leaveTrace t := by
  have checked : checkFragment frameImage 1012 leave = true := by decide +kernel
  apply observations_public checked same.pc
  rw [epilogue_events, epilogue_events, same.stack]

end Crypto.P256.PointLoad.RISCV64
