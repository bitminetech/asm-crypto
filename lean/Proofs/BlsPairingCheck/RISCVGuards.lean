import Proofs.BlsPairingCheck.RISCVRouteTrace
import Proofs.BlsPairingCheck.Counter

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)


theorem Cursor.initial_effect (h : Cursor start sc l Route.initial.offset i n k s) (bound : n < 2^64) :
    Routed l start.pc i n k (if n = 0 then 102 else 104) s (runDecoded Route.initial.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,Crypto.RISCV64.Branch.taken,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.drain_effect (h : Cursor start sc l Route.drain.offset i n k s) (bound : k < 2^64) :
    Routed l start.pc i n k (if k = 0 then 298 else 216) s (runDecoded Route.drain.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  have z : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := word_eq bound 0 (by decide)
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : k = 0
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,Crypto.RISCV64.Branch.taken,
    work,output,remn,cur,num,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.restart_effect (h : Cursor start sc l Route.restart.offset i n k s) (bound : n < 2^64) :
    Routed l start.pc i n 0 (if n = 0 then 298 else 104) s (runDecoded Route.restart.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  have z : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := word_eq bound 0 (by decide)
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases hn : n = 0
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,Crypto.RISCV64.Branch.taken,reset,
    work,output,remn,cur,pos,BitVec.add_assoc,z,hn]
  all_goals rfl

theorem Cursor.vacant_effect (h : Cursor start sc l Route.vacant.offset i n k s) :
    Routed l start.pc i n k 298 s (runDecoded Route.vacant.ops s) := by
  have pos := h.pc
  simp only [Route.offset] at pos
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Route.ops,runDecoded,scalar_step,Instruction.step,CPU.reg,
    work,output,remn,cur,num,pos,BitVec.add_assoc]
  all_goals rfl

#print axioms Cursor.initial_effect
#print axioms Cursor.drain_effect
#print axioms Cursor.restart_effect
#print axioms Cursor.vacant_effect

end Crypto.BlsPairingCheck.RISCV64
