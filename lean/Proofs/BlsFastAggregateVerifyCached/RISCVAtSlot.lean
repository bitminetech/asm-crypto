import Proofs.BlsFastAggregateVerifyCached.RISCVLocatePath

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
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

structure AtSlot (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (s t : CPU) : Prop where
  pos : t.pc = base + 206#64
  resident : Resident l msg a (n+1) left t
  input : t.reg 25#5 = (l.table.input i).base
  entry : t.reg 26#5 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : LocateAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)

include h g ok in
theorem LoopTop.slot_pair (q : LocateAccess l msg dst base b)
    (u : LoopTop l msg base b keys n (i::tail) point d t)  :
    ∃ s' t' e, List.length e ≤ 12 ∧
      Replay base s e s' ∧ Replay base t e t' ∧
      AtSlot l msg base a n i (i::tail).length s s' ∧
      AtSlot l msg base b n i (i::tail).length t t' := by

  obtain ⟨e,len,v,w⟩ := g.address_pair h ok q u
  have valid := h.entry.inputs.valid.table
  exact ⟨_,_,e,len.le,v,w,
    ⟨g.located_pc valid ok,g.current.locate,g.addresses.1,g.addresses.2,located_memory _⟩,
    ⟨u.located_pc valid ok,u.current.locate,u.addresses.1,u.addresses.2,located_memory _⟩⟩

#print axioms LoopTop.slot_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
