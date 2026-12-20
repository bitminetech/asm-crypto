import Proofs.BlsFastAggregateVerifyCached.RISCVBoundPath
import Proofs.BlsFastAggregateVerifyCached.RISCVAheadReplay
import Proofs.BlsFastAggregateVerifyCached.Addresses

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

structure LocateAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop extends WalkAccess l msg dst base a where
  strideRead : (Access.read (l.table.cache.base+8) .double).permitted a.mem = true
  offsetRead : (Access.read (l.table.cache.base+16) .double).permitted a.mem = true

variable {keys : KeyTable} {c d : Cache} {n i left : Nat} {tail : List Nat} {point : G1 Fp}

def located (s : CPU) := execute addresses (guarded s)

theorem located_memory (s : CPU) : memory (located s) = memory s :=
  (address_effect (guarded s)).memory.trans (guard_memory s)

theorem Resident.locate (r : Resident l msg a n left s) :
    Resident l msg a (n+1) left (located s) := by
  have f := address_effect (guarded s)
  have h := r.advance
  refine ⟨⟨f.keys.trans h.regs.key,f.index.trans h.regs.cursor,f.cache.trans h.regs.cache,
    f.stop.trans h.regs.message,f.r21.trans h.regs.signature,f.r22.trans h.regs.work,
    f.r23.trans h.regs.output,f.r24.trans h.regs.remaining⟩,f.stack.trans h.sp,?_,
    ⟨f.r3.trans h.fixed.gp,f.r4.trans h.fixed.tp⟩⟩
  rw [located_memory]
  exact r.saved

variable (g : LoopTop l msg base a keys n (i::tail) point c s)

include g in
theorem LoopTop.addresses :
    (located s).reg 25#5 = (l.table.input i).base ∧
    (located s).reg 26#5 = (l.table.slot i).base := by
  have r := g.current.advance.regs
  have f := address_effect (guarded s)
  unfold located
  rw [f.input,f.entry,inputAt,slotAt,r.key,r.cache,g.accessed]
  exact ⟨g.data.table.key_mul i,g.data.table.slot_mul i⟩

include g in
theorem LoopTop.located_pc (valid : l.table.Valid) (within : i < l.table.count) :
    (located s).pc = base + 206#64 := by
  rw [located,(address_effect _).pc,g.test valid,if_pos within,BitVec.add_assoc]
  rfl

variable (h : LocateAccess l msg dst base a) (within : i < l.table.count)

include h g within in
theorem LoopTop.address_path : Replay base (guarded s) (Wrapper.addressLog (guarded s)) (located s) := by
  have keep : Retained a.mem s.mem := g.data.effect.access
  have pc := g.test h.entry.inputs.valid.table
  rw [if_pos within] at pc
  apply Wrapper.address_linked _ pc (h.entry.image (guarded s) g.data.effect)
    (h.entry.code (guarded s) g.data.effect)
  · rw [g.current.advance.regs.cache]
    exact retained_access keep _ h.strideRead
  · rw [g.current.advance.regs.cache]
    exact retained_access keep _ h.offsetRead

include h g within in
theorem LoopTop.address_pair (q : LocateAccess l msg dst base b)
    (j : LoopTop l msg base b keys n (i::tail) point d t) :
    ∃ e, List.length e = 12 ∧ Replay base s e (located s) ∧ Replay base t e (located t) := by
  obtain ⟨e,len,u,v⟩ := g.guard_pair h.toWalkAccess q.toWalkAccess j
  have eq : Wrapper.addressLog (guarded s) = Wrapper.addressLog (guarded t) := by
    rw [Wrapper.addressLog,Wrapper.addressLog,g.test h.entry.inputs.valid.table,
      j.test h.entry.inputs.valid.table,g.current.advance.regs.cache,j.current.advance.regs.cache]
  refine ⟨_,?_,u.append (g.address_path h within),?_⟩
  · rw [List.length_append,len];rfl
  · rw [eq]
    exact v.append (j.address_path q within)

#print axioms located_memory
#print axioms Resident.locate
#print axioms LoopTop.addresses
#print axioms LoopTop.located_pc
#print axioms LoopTop.address_path
#print axioms LoopTop.address_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
