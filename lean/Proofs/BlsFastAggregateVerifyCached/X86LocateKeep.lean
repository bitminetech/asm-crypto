import Proofs.BlsFastAggregateVerifyCached.X86Peek
import Proofs.BlsFastAggregateVerifyCached.X86Locate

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


open Crypto.X86_64 (byteView_read64)

def hinted (s : Cpu) := execute hintCode s
def located (s : Cpu) := execute addresses s

variable {n left i : Nat} {keys : KeyTable} {c : Cache}
variable (r : Resident l msg a n left s)

theorem kept_mem (e : Kept s t) : memory t = memory s := by rw [memory,memory,e.memory]

include r in
theorem Resident.transfer (e : Kept s t) : Resident l msg a n left t := by
  refine ⟨⟨e.keys.trans r.regs.key,e.index.trans r.regs.cursor,e.cache.trans r.regs.cache,
    e.work.trans r.regs.work⟩,e.stack.trans r.sp,?_,e.live,?_,e.direction.trans r.direction⟩
  · rw [kept_mem e];exact r.saved
  · rw [kept_mem e];exact r.spills

include r in
theorem Resident.test : Resident l msg a n left (tested s) :=
  r.transfer ⟨rfl,r.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include r in
theorem Resident.peek : Resident l msg a n left (peeked s) :=
  r.transfer ⟨rfl,r.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include r in
theorem Resident.hint : Resident l msg a n left (hinted s) :=
  r.transfer (hint_state s r.live).1

include r in
theorem Resident.place : Resident l msg a n left (located s) :=
  r.transfer (address_state s r.live).1

theorem hint_index (s : Cpu) (live : s.ms = none) :
    (hinted s).regs.get .rax = s.regs.get .rax := (hint_state s live).1.current
theorem hint_memory (s : Cpu) (live : s.ms = none) :
    memory (hinted s) = memory s := kept_mem (hint_state s live).1
theorem located_memory (s : Cpu) (live : s.ms = none) :
    memory (located s) = memory s := kept_mem (address_state s live).1
theorem located_pc (s : Cpu) (live : s.ms = none) :
    (located s).rip = s.rip+27#64 := (address_state s live).2.1

include r in
theorem Resident.bases (e : l.table.Encoding keys c (memory s)) (i : Nat) :
    inputAt s (BitVec.ofNat 64 i) = (l.table.input i).base ∧
    slotAt s (BitVec.ofNat 64 i) = (l.table.slot i).base := by
  constructor
  · rw [inputAt,r.regs.key,r.regs.cache,byteView_read64]
    exact e.key_addr _
  · rw [slotAt,r.regs.cache,byteView_read64]
    exact e.slot_addr _

include r in
theorem Resident.addresses (e : l.table.Encoding keys c (memory s))
    (idx : s.regs.get .rax = BitVec.ofNat 64 i) :
    (located s).regs.get .r14 = (l.table.input i).base ∧
    (located s).regs.get .r15 = (l.table.slot i).base := by

  obtain ⟨key,slot⟩ := (address_state s r.live).2.2
  unfold located
  rw [key,slot]
  rw [idx]
  exact r.bases e i

#print axioms kept_mem
#print axioms Resident.transfer
#print axioms Resident.test
#print axioms Resident.peek
#print axioms Resident.hint
#print axioms Resident.place
#print axioms hint_index
#print axioms hint_memory
#print axioms located_memory
#print axioms located_pc
#print axioms Resident.bases
#print axioms Resident.addresses

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
