import Proofs.Secp256k1Decompress.RISCVEntry
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (caller_enter_execution callerEnter savedBase reservedStack)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.RISCV64 (reg_put)

theorem enter_eq : enter = callerEnter 160 := by decide +kernel

theorem saved_base (s : CPU) : (savedArea s).base = s.reg 2 - 112#64 := by
  change s.reg 2 - 816#64 + 704#64 = _
  bv_omega

theorem local_base (s : CPU) : (localsArea s).base = s.reg 2 - 272#64 := by
  change s.reg 2 - 816#64 + 544#64 = _
  bv_omega

theorem Invocation.saved_valid {base : BitVec 64} {s : CPU} (c : Invocation base s) : (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.stackRead.extent (by exact Nat.le_refl 816)

theorem Invocation.saved_inside {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    ∀ p, (savedArea s).Contains p → (stackBuffer s).Contains p :=
  regionSlice_inside _ _ _ c.stackRead.extent (by exact Nat.le_refl 816)

structure Saved (s u : CPU) : Prop where
  stack : u.reg 2 = (localsArea s).base
  input : u.reg 10 = (inputBuffer s).base
  output : u.reg 11 = (outputBuffer s).base
  pc : u.pc = s.pc + 28#64
  outside : ∀ p, ¬(savedArea s).Contains p → u.mem.cells p = s.mem.cells p

theorem Invocation.saved {base : Addr} {s : CPU} (c : Invocation base s) : Saved s (opened s) := by
  unfold opened
  rw [enter_eq]
  obtain ⟨regs,pc,memory⟩ := caller_enter_execution s 160
  have read (r : Crypto.RISCV64.Reg) :
      (execute (callerEnter 160) s).reg r = (s.put 2#5 (reservedStack s 160)).reg r := by
    unfold CPU.reg
    rw [regs]
  refine ⟨?_,?_,?_,pc,?_⟩
  · rw [read,reg_put,local_base]; rfl
  · rw [read,reg_put]; rfl
  · rw [read,reg_put]; rfl
  · intro p outside
    have delta := caller_outside_delta _ c.saved_valid p outside
    rw [saved_base] at delta
    rw [memory]
    apply writeWords_outside
    change 112 ≤ (p - (s.reg 2 - 112#64)).toNat at delta
    exact Nat.le_trans (by decide : 104 ≤ 112) delta

end Crypto.Secp256k1.Decompress.RISCV64
