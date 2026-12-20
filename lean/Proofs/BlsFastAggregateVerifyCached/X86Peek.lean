import Proofs.BlsFastAggregateVerifyCached.X86BoundPath
import Proofs.BlsFastAggregateVerifyCached.X86AheadReplay
import Proofs.BlsFastAggregateVerifyCached.Addresses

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

def first (s : Cpu) := tested (guarded s)
def second (s : Cpu) := peeked (first s)

variable {keys : KeyTable} {c : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

theorem first_memory (s : Cpu) : memory (first s) = memory s := rfl
theorem second_memory (s : Cpu) : memory (second s) = memory s := rfl

theorem first_index (s : Cpu) : (first s).regs.get .rax = (guarded s).regs.get .rax := rfl
theorem second_index (s : Cpu) : (second s).regs.get .rax = (guarded s).regs.get .rax := rfl

variable (g : LoopTop l msg base a keys n (i::tail) point c s)
include g in
theorem LoopTop.first_pc (v : l.table.Valid) (ok : i < l.table.count) :
    (first s).rip = if tail = [] then base + 373#64 else base + 307#64 := by
  have rem : remaining (guarded s) = BitVec.ofNat 64 (i::tail).length := by
    rw [remaining,g.current.advance.sp,byteView_read64]
    exact g.current.spills.remaining
  simp only [first,tested]
  rw [g.test v,if_pos ok,rem]
  simp only [Table.remaining_one v g.length,BitVec.add_assoc]
  split <;> rfl

variable (p : LoopTop l msg base a keys n (i::j::tail) point c s)
include p

theorem LoopTop.peek_value : peekWord (first s) = BitVec.ofNat 64 j := by
  change s.mem.readSize .q ((guarded s).regs.get .rbp) = _
  rw [p.current.advance.regs.cursor,byteView_read64]
  exact p.data.table.current (Table.drop_next p.progress)

theorem LoopTop.next_value : (second s).regs.get .rcx = BitVec.ofNat 64 j := by
  rw [← p.peek_value]
  rfl

theorem LoopTop.peek_limit : limitWord (first s) = (memory s).read64 (l.table.cache.base+24#64) := by
  rw [limitWord,show (first s).regs.get .r12 = l.table.cache.base from
    p.current.advance.regs.cache]
  exact byteView_read64 _ _

theorem LoopTop.second_pc (v : l.table.Valid) (ok : i < l.table.count) :
    (second s).rip = if j < l.table.count then base + 318#64 else base + 373#64 := by
  have test := p.data.table.test v (Table.drop_next p.progress)
  rw [p.data.table.current (Table.drop_next p.progress)] at test
  simp only [second,peeked]
  rw [p.first_pc v ok,if_neg (List.cons_ne_nil _ _),p.peek_value,p.peek_limit]
  simp only [test,BitVec.add_assoc]
  split <;> rfl

#print axioms first_memory
#print axioms second_memory
#print axioms first_index
#print axioms second_index
#print axioms LoopTop.first_pc
#print axioms LoopTop.peek_value
#print axioms LoopTop.next_value
#print axioms LoopTop.peek_limit
#print axioms LoopTop.second_pc

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
