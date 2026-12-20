import Proofs.BlsFastAggregateVerifyCached.X86Following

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
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

variable (h : RoundAccess l msg dst base fast auth a)
  (z : Moved l msg base a n (tail.length+1) keys c point t)
  (progress : l.table.indices.drop n = tail)
  (length : n + tail.length = l.table.indices.length)

include h z in
theorem Moved.path : LinkedReplay (profileWrapperFamily fast base) auth t (latchTrace t) (latched t) := by

  apply latch_path t z.pc z.resident.live (h.entry.image t z.data.effect) h.entry.code
  · rw [latchRows,z.resident.sp]
    intro d member
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact h.lengthRead
    · exact h.countWrite
  · exact (h.entry.code.code 277 (by cases fast <;> decide +kernel)).1

include h z progress length in
theorem Moved.pair {y : Cpu} (r : RoundAccess l msg dst base fast right b)
    (other : Moved l msg base b n (tail.length+1) keys d point y)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (latched t) ∧
      LinkedReplay (profileWrapperFamily fast base) right y e (latched y) ∧
      Following l msg base a keys n tail point c (latched t) ∧
      Following l msg base b keys n tail point d (latched y) := by
  refine ⟨_,rfl,z.path h,?_,z.follow h progress length,other.follow r progress length⟩

  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have eq : latchTrace t = latchTrace y := by
    rw [latchTrace,latchTrace,latchRows,latchRows,z.pc,other.pc,z.resident.sp,other.resident.sp,sp]
  rw [eq]
  exact other.path r

theorem LoopTop.reject (g : LoopTop l msg base a keys n (i::tail) point c s)
    (v : l.table.Valid) (bad : ¬i < l.table.count) :
    Finished l msg base a keys none c (guarded s) := by
  refine .reject ?_ g.current.advance (p := point) ?_
  · rw [g.test v,if_neg bad];rfl
  · rw [guard_memory];exact g.data

theorem Resolved.reject (e : Resolved l msg base a n i j keys c point t)
    (bad : keyRejected keys i = true) :
    Finished l msg base a keys none (updated keys c i) t :=
  .reject (by rw [e.pos,if_pos bad]) e.resident e.data

#print axioms Moved.path
#print axioms Moved.pair
#print axioms LoopTop.reject
#print axioms Resolved.reject

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
