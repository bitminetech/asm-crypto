import Proofs.BlsFastAggregateVerifyCached.X86StartPair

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


structure LoopRegs (l : Layout) (msg : Input l.hash l.msg) (n left : Nat) (s : Cpu) : Prop where
  key : s.regs.get .rbx = l.table.keys
  cursor : s.regs.get .rbp = (l.table.index n).base
  cache : s.regs.get .r12 = l.table.cache.base
  work : s.regs.get .r13 = l.scratch.base + 8#64

theorem chosen_bindings (s : Cpu) :
    (chosen s).regs.get .rbx = s.regs.get .rdi ∧
    (chosen s).regs.get .r12 = s.regs.get .rdx ∧
    (chosen s).regs.get .r13 = s.regs.get .r9 + 8#64 ∧
    (chosen s).regs.get .rax = count s := by
  simp (config := {decide := true}) [chosen,Regs.get_set_ne]

theorem advanced_bindings (s : Cpu) :
    (advanced s).regs.get .rbx = s.regs.get .rbx ∧
    (advanced s).regs.get .rbp = cursorOffset s + s.regs.get .rsi ∧
    (advanced s).regs.get .r12 = s.regs.get .r12 ∧
    (advanced s).regs.get .r13 = s.regs.get .r13 := by
  simp (config := {decide := true}) [advanced,Regs.get_set_ne]

theorem advanced_offset (s : Cpu) :
    cursorOffset s = (memory (advanced s)).read64 (s.regs.get .rsi+8#64) :=
  Crypto.X86_64.byteView_read64 _ _

variable (h : Launch l msg dst base fast auth a) (fit : l.fits) (more : l.table.indices ≠ [])
include h fit more

theorem Launch.loop_regs : LoopRegs l msg 0 l.table.indices.length (seeded a) := by
  have e := h.post.preserved h.entry.inputs
    (h.entry.inputs.valid.clear_table (h.entry.before_clear.preserved h.entry.inputs h.table))

  have o : cursorOffset (chosen (checked a)) = BitVec.ofNat 64 l.table.start := by
    rw [advanced_offset,chosen_index,h.entry.arg_indices]
    exact e.start
  obtain ⟨key,cache,work,_⟩ := chosen_bindings (checked a)
  obtain ⟨k,c,d,w⟩ := advanced_bindings (chosen (checked a))
  obtain ⟨_,_,_,_,cur,ca,wo,ke⟩ :=
    prepare_effect (initial a) base (h.position fit more) h.live h.room auth h.grants.2
  unfold seeded
  constructor
  · rw [ke,initial,k,key,h.entry.arg_key]
  · rw [cur,initial,c,o,chosen_index,h.entry.arg_indices,constant_first,BitVec.add_comm]
  · rw [ca,initial,d,cache,h.entry.arg_cache]
  · rw [wo,initial,w,work,h.entry.arg_work]

#print axioms chosen_bindings
#print axioms advanced_bindings
#print axioms advanced_offset
#print axioms Launch.loop_regs

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
