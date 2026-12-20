import Proofs.BlsFastAggregateVerifyCached.RISCVLoop
import Proofs.BlsFastAggregateVerifyCached.RISCVGuardReplay
import Proofs.BlsFastAggregateVerifyCached.Boundary

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)

variable {keys : KeyTable} {c : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

theorem guard_memory (s : CPU) : memory (guarded s) = memory s := rfl

theorem guard_stack (s : CPU) : (guarded s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [guarded,CPU.reg,CPU.put]

theorem guard_pc (s : CPU) : (guarded s).pc =
    if (indexWord s).toNat < (limitWord s).toNat then s.pc+14#64
    else s.pc+262#64 := by split <;> simp_all [guarded,CPU.put]

theorem guard_regs {left : Nat} (r : LoopRegs l msg n left s) :
    LoopRegs l msg (n+1) left (guarded s) := by
  cases r
  constructor <;> simp_all (config := {decide := true}) [guarded,CPU.reg,CPU.put,Table.index_next]

theorem guard_fixed (s : CPU) : BlsXmd.RISCV64.Plain s (guarded s) := by
  constructor <;> simp (config := {decide := true}) [guarded,CPU.reg,CPU.put]

theorem Resident.advance {left : Nat} (h : Resident l msg a n left s) :
    Resident l msg a (n+1) left (guarded s) := by
  refine ⟨guard_regs h.regs,(guard_stack s).trans h.sp,by rw [guard_memory];exact h.saved,
    ⟨(guard_fixed _).gp.trans h.fixed.gp,(guard_fixed _).tp.trans h.fixed.tp⟩⟩

variable (g : LoopTop l msg base a keys n (i::tail) point c s)
include g

theorem LoopTop.index : indexWord s = (memory s).read64 (l.table.index n).base := by
  change s.mem.read64 (s.reg 18#5) = _
  rw [g.current.regs.cursor]
  rfl

theorem LoopTop.limit : limitWord s = (memory s).read64 (l.table.cache.base+24#64) := by
  change s.mem.read64 (s.reg 19#5+24) = _
  rw [g.current.regs.cache]
  rfl

theorem LoopTop.test (v : l.table.Valid) :
    (guarded s).pc = if i < l.table.count then base + 180#64
      else base + BitVec.ofNat 64 (reportOffset false) := by
  rw [guard_pc,g.index,g.limit,g.pc]
  simp only [g.data.table.test v g.progress,BitVec.add_assoc]
  rfl

theorem LoopTop.accessed : (guarded s).reg 5#5 = BitVec.ofNat 64 i := by
  have get : (guarded s).reg 5#5 = indexWord s := by
    simp (config := {decide := true}) [guarded,CPU.reg,CPU.put]
  rw [get,g.index,g.data.table.current g.progress]

#print axioms guard_memory
#print axioms guard_stack
#print axioms guard_pc
#print axioms guard_regs
#print axioms guard_fixed
#print axioms Resident.advance
#print axioms LoopTop.index
#print axioms LoopTop.limit
#print axioms LoopTop.test
#print axioms LoopTop.accessed

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
