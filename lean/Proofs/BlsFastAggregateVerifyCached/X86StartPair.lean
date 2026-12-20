import Proofs.BlsFastAggregateVerifyCached.X86Start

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

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsXmd.X86_64 (record)
variable (h : Launch l msg dst base fast auth a) (q : Launch l msg dst base fast right b)
  (sp : a.regs.get .rsp = b.regs.get .rsp) (fit : l.fits) (more : l.table.indices ≠ [])

include h q sp fit more

theorem Launch.paired :
    ∃ e, List.length e = 67 ∧ LinkedReplay (profileWrapperFamily fast base) auth a e (seeded a) ∧
      LinkedReplay (profileWrapperFamily fast base) right b e (seeded b) := by
  have st : (stack a).body = (stack b).body := by simp only [Stack.body,stack,sp]
  have same := h.stack_eq.trans (st.trans q.stack_eq.symm)
  obtain ⟨e,len,u,v⟩ := h.toListing.prefix q.toListing sp fit

  have eq := setup_public (initial a) (initial b) base (h.position fit more)
    (q.position fit more) h.live q.live same h.room auth right h.grants.2 q.grants.2
  have pos := (h.entry.choice_pc h.valid h.table fit).trans
    (q.entry.choice_pc q.valid q.table fit).symm
  have rows : cursorRows (chosen (checked a)) = cursorRows (chosen (checked b)) := by
    rw [cursorRows,cursorRows,chosen_stack,chosen_stack,h.entry.checked_stack,q.entry.checked_stack,
      st,chosen_index,chosen_index,h.entry.arg_indices,q.entry.arg_indices]
  refine ⟨_,?_,(u.append (h.advance fit more)).append (h.init_path fit more),
    ?_⟩
  · rw [List.length_append,List.length_append,len,setup_length]
    rfl
  · rw [pos,rows,eq]
    exact (v.append (q.advance fit more)).append (q.init_path fit more)

#print axioms Launch.paired

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
