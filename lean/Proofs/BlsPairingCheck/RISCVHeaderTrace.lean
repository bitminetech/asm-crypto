import Proofs.BlsPairingCheck.RISCVHeader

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)


theorem length_limit (s : Crypto.RISCV64.CPU) : (lengthEvents s).length ≤ 3 := by
  exact (by decide : 3 ≤ 3)

variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

theorem length_public
    (p : Pointers l i 0 0 s) (q : Pointers l i 0 0 t) (pc : s.pc = t.pc) :
    lengthEvents s = lengthEvents t := by
  have shape (z : CPU) : lengthEvents z =
      nativeEvents [[.fetch z.pc 2],[.fetch (z.pc + 2#64) 4],
        [.fetch (z.pc + 2#64 + 4#64) 4,.write (z.reg 18 + 1152#64) .double]] := by
    have store (w : CPU) : (scalar (.store .double 5 18 1152) 4).accesses w =
        [.fetch w.pc 4,.write (w.reg 18 + 1152#64) .double] := rfl
    have add (w : CPU) (j : Crypto.RISCV64.Reg) (d : Word) (k : Nat) :
        (scalar (.addi 5 j d) k).accesses w = [.fetch w.pc k] := rfl
    simp only [store,add,lengthEvents,lengthCode,finalArgs,List.cons_append,List.nil_append,List.take_succ_cons,
      List.take_zero,observations,scalar_step,Instruction.step,CPU.advance,CPU.put]
    simp (config := {decide := true}) [CPU.reg]
  rw [shape,shape,pc,p.work,q.work]

#print axioms length_limit
#print axioms length_public

end Crypto.BlsPairingCheck.RISCV64
