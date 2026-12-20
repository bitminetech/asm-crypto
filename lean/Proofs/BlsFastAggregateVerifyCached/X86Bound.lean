import Proofs.BlsFastAggregateVerifyCached.X86Loop
import Proofs.BlsFastAggregateVerifyCached.X86GuardReplay
import Proofs.BlsFastAggregateVerifyCached.Boundary

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.X86_64 (byteView_read64)

variable {keys : KeyTable} {c : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

theorem guard_memory (s : Cpu) : memory (guarded s) = memory s := rfl

theorem guard_stack (s : Cpu) : (guarded s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [guarded,Regs.get_set_ne]

theorem guard_pc (s : Cpu) : (guarded s).rip =
    if (indexWord s).toNat < (limitWord s).toNat then s.rip+19#64
    else s.rip+729#64 := rfl

theorem guard_regs {left : Nat} (r : LoopRegs l msg n left s) :
    LoopRegs l msg (n+1) left (guarded s) := by
  cases r
  constructor <;> simp_all (config := {decide := true}) [guarded,Regs.get_set_ne,Table.index_next]

theorem guard_live (s : Cpu) : (guarded s).ms = s.ms := rfl

theorem guard_direction (s : Cpu) : (guarded s).flags.df = s.flags.df := rfl

theorem Resident.advance {left : Nat} (h : Resident l msg a n left s) :
    Resident l msg a (n+1) left (guarded s) := by
  refine ⟨guard_regs h.regs,(guard_stack s).trans h.sp,by rw [guard_memory];exact h.saved,
    (guard_live s).trans h.live,by rw [guard_memory];exact h.spills,(guard_direction _).trans h.direction⟩

variable (g : LoopTop l msg base a keys n (i::tail) point c s)
include g

theorem LoopTop.index : indexWord s = (memory s).read64 (l.table.index n).base := by
  rw [indexWord,g.current.regs.cursor]
  exact byteView_read64 _ _

theorem LoopTop.limit : limitWord s = (memory s).read64 (l.table.cache.base+24#64) := by
  rw [limitWord,g.current.regs.cache]
  exact byteView_read64 _ _

theorem LoopTop.test (v : l.table.Valid) :
    (guarded s).rip = if i < l.table.count then base + 296#64
      else base + BitVec.ofNat 64 (reportOffset false) := by
  rw [guard_pc,g.index,g.limit,g.pc]
  simp only [g.data.table.test v g.progress,BitVec.add_assoc]
  rfl

theorem LoopTop.accessed : (guarded s).regs.get .rax = BitVec.ofNat 64 i := by
  have get : (guarded s).regs.get .rax = indexWord s := by
    simp (config := {decide := true}) [guarded,Regs.get_set_ne]
  rw [get,g.index,g.data.table.current g.progress]

#print axioms guard_memory
#print axioms guard_stack
#print axioms guard_pc
#print axioms guard_regs
#print axioms guard_live
#print axioms guard_direction
#print axioms Resident.advance
#print axioms LoopTop.index
#print axioms LoopTop.limit
#print axioms LoopTop.test
#print axioms LoopTop.accessed

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
