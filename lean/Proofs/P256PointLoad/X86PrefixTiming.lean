import Proofs.P256PointLoad.X86Trace
import Proofs.P256PointLoad.X86Parsing

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (return_observations)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

theorem start_public {base : Val} {a b : Invocation base} (same : SamePublic a b)
    (left : Engine a (tagDispatch a.cpu)) (right : Engine b (tagDispatch b.cpu)) :
    startTrace a.cpu = startTrace b.cpu := by
  apply parent_public prologue_checked (a.entry.trans b.entry.symm) left.running right.running
  rw [prologue_events a.cpu a.live, prologue_events b.cpu b.live, same.stack]
  have key : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi := same.input
  rw [key]

theorem check_public {s t : Cpu} (same : PublicAddresses s t) (second : Bool)
    (activeA : s.ms = none) (activeB : t.ms = none)
    (endA : (execute (rangeCheck (inputOffset second) (rejectionOffset second)) s).ms = none)
    (endB : (execute (rangeCheck (inputOffset second) (rejectionOffset second)) t).ms = none) :
    coordinateTrace second s = coordinateTrace second t := by
  apply parent_public (coordinate_checked second) same.pc endA endB
  rw [coordinate_observations s _ _ activeA, coordinate_observations t _ _ activeB, same.input, same.constants]

theorem store_public {s t : Cpu} (same : PublicAddresses s t) (second : Bool)
    (activeA : s.ms = none) (activeB : t.ms = none) :
    storeTrace second s = storeTrace second t := by
  have checked : checkPath (storeOffset second) (storeAt second) = true := by cases second <;> decide +kernel
  apply parent_public checked same.pc
    (store_coordinate_effect s _ _ activeA).live (store_coordinate_effect t _ _ activeB).live
  rw [store_events s second activeA, store_events t second activeB, same.stack]

theorem leave_public {s t : Cpu} (same : PublicAddresses s t)
    (activeA : s.ms = none) (activeB : t.ms = none)
    (endA : (execute leave s).ms = none) (endB : (execute leave t).ms = none) :
    leaveTrace s = leaveTrace t := by
  apply parent_public epilogue_checked same.pc endA endB
  unfold leave
  rw [return_observations s 136#64 7 activeA, return_observations t 136#64 7 activeB, same.stack]

end Crypto.P256.PointLoad.X86_64
