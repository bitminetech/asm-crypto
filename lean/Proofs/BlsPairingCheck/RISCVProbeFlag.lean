import Proofs.BlsPairingCheck.RISCVProbeLoop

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

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)


def zeroFlag (s : Crypto.RISCV64.CPU) : Bool := s.reg 5 == 0#64

def endEvents (q : Probe) (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations (probeFinish q) s)

theorem end_limit (q : Probe) (s : Crypto.RISCV64.CPU) : (endEvents q s).length ≤ 2 := by
  cases q
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 1 ≤ 2)
  · exact (by decide : 0 ≤ 2)

theorem Cursor.decide_probe {hit : Bool} (h : Cursor start sc l (compareAt q) i n k s)
    (v : (s.reg 5 == 0#64) = hit) :
    let t := runDecoded (probeFinish q) s
    Routed l start.pc i n k (probeNext q hit) s t ∧ zeroFlag t = hit := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := h.ptrs
  have pc := h.pc
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num v
  cases q <;> simp only [compareAt] at pc
  all_goals cases hit
  all_goals refine ⟨⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [probeFinish,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,Crypto.RISCV64.Branch.taken,
    zeroFlag,probeNext,work,output,remn,cur,num,pc,BitVec.add_assoc,v]
  all_goals rfl

#print axioms end_limit
#print axioms Cursor.decide_probe

end Crypto.BlsPairingCheck.RISCV64
