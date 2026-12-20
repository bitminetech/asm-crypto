import Proofs.BlsFastAggregateVerifyCached.ARMBoundPath
import Proofs.BlsFastAggregateVerifyCached.ARMAheadReplay
import Proofs.BlsFastAggregateVerifyCached.Addresses

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {fast : Bool}

def first (s : State) := tested (guarded s)
def second (s : State) := peeked (first s)

variable {keys : KeyTable} {c : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

theorem first_memory (s : State) : memory (first s) = memory s := rfl
theorem second_memory (s : State) : memory (second s) = memory s := rfl

theorem first_index (s : State) : (first s).readReg64 .x9 = (guarded s).readReg64 .x9 := rfl
theorem second_index (s : State) : (second s).readReg64 .x9 = (guarded s).readReg64 .x9 := rfl

variable (g : LoopTop l msg base fast a keys n (i::tail) point c s)
include g in
theorem LoopTop.first_pc (v : l.table.Valid) (ok : i < l.table.count) :
    (first s).pc = if tail = [] then base + 268#64 else base + 208#64 := by
  have rem : (guarded s).readReg64 .x26 = BitVec.ofNat 64 (i::tail).length := by
    exact g.current.advance.regs.remaining
  simp only [first,tested,State.setPC,State.setPState]
  rw [g.test v,if_pos ok,rem]
  simp only [Table.remaining_one v g.length,BitVec.add_assoc]
  split <;> rfl

variable (p : LoopTop l msg base fast a keys n (i::j::tail) point c s)
include p

theorem LoopTop.peek_value : peekWord (first s) = BitVec.ofNat 64 j := by
  change s.mem.read64 ((guarded s).readReg64 .x20) = _
  rw [p.current.advance.regs.cursor]
  exact p.data.table.current (Table.drop_next p.progress)

theorem LoopTop.next_value : (second s).readReg64 .x11 = BitVec.ofNat 64 j := by
  rw [← p.peek_value]
  rfl

theorem LoopTop.peek_limit : (first s).readReg64 .x10 = (memory s).read64 (l.table.cache.base+24#64) := by
  exact p.limit

theorem LoopTop.second_pc (v : l.table.Valid) (ok : i < l.table.count) :
    (second s).pc = if j < l.table.count then base + 220#64 else base + 268#64 := by
  have test := p.data.table.test v (Table.drop_next p.progress)
  rw [p.data.table.current (Table.drop_next p.progress)] at test
  simp only [second,peeked,State.setPC,State.setPState]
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

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
