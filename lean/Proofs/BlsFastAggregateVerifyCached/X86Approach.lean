import Proofs.BlsFastAggregateVerifyCached.X86HintPair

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

inductive Traverse (fast : Bool) (base : Address) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s t e} (run : LinkedReplay (profileWrapperFamily fast base) auth s e t) :
      Traverse fast base auth s e t
  | locate {s t e} (run : LinkedReplay (locateFamily fast base) auth s e t) :
      Traverse fast base auth s e t
  | append {s u t e f} (left : Traverse fast base auth s e u) (right : Traverse fast base auth u f t) :
      Traverse fast base auth s (e ++ f) t

structure Arrived (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (s t : Cpu) : Prop where
  pos : t.rip = base + 373#64
  resident : Resident l msg a (n+1) left t
  index : t.regs.get .rax = BitVec.ofNat 64 i
  mem : memory t = memory s

variable (h : LocateAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
variable (p : LoopTop l msg base a keys n (i::j::tail) point c s)

include p in
theorem LoopTop.after_hint (v : l.table.Valid) (within : i < l.table.count) (valid : j < l.table.count) :
    Arrived l msg base a n i (i::j::tail).length s (hinted (second s)) := by
  refine ⟨?_,p.second_regs.hint,?_,?_⟩
  · unfold hinted
    rw [(hint_state _ p.second_regs.live).2,p.second_pc v within,if_pos valid,BitVec.add_assoc]
    rfl
  · rw [hint_index _ p.second_regs.live,second_index,p.accessed]
  · rw [hint_memory _ p.second_regs.live,second_memory]

include p in
theorem LoopTop.without_hint (v : l.table.Valid) (within : i < l.table.count) (out : ¬ j < l.table.count) :
    Arrived l msg base a n i (i::j::tail).length s (second s) := by
  refine ⟨?_,p.second_regs,?_,second_memory _⟩
  · rw [p.second_pc v within,if_neg out]
  · rw [second_index,p.accessed]

theorem LoopTop.last (u : LoopTop l msg base a keys n (i::[]) point c s) (v : l.table.Valid) (within : i < l.table.count) :
    Arrived l msg base a n i (i::[]).length s (first s) := by
  refine ⟨?_,u.current.advance.test,?_,first_memory _⟩
  · rw [u.first_pc v within,if_pos rfl]
  · rw [first_index,u.accessed]

include h g ok in
theorem LoopTop.arrive_pair (q : LocateAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ s' t' e, List.length e ≤ 21 ∧
      Traverse fast base auth s e s' ∧ Traverse fast base right t e t' ∧
      Arrived l msg base a n i (i::tail).length s s' ∧
      Arrived l msg base b n i (i::tail).length t t' := by
  have v := h.entry.inputs.valid.table
  cases tail with
  | nil =>
    obtain ⟨e,len,lrun,rrun⟩ := g.left_pair h ok q u same
    exact ⟨_,_,_,by rw [len];decide,.wrapper lrun,.wrapper rrun,g.last v ok,u.last v ok⟩
  | cons j rest =>
    obtain ⟨e,len,lrun,rrun⟩ := g.next_pair h ok q u same
    by_cases valid : j < l.table.count
    · obtain ⟨f,count,left,right⟩ := g.hint_pair h ok valid q u
      refine ⟨_,_,_,?_,.append (.wrapper lrun) (.locate left),.append (.wrapper rrun) (.locate right),
        g.after_hint v ok valid,u.after_hint v ok valid⟩
      rw [List.length_append,len,count]
    · exact ⟨_,_,_,by rw [len];decide,.wrapper lrun,.wrapper rrun,
        g.without_hint v ok valid,u.without_hint v ok valid⟩

#print axioms LoopTop.after_hint
#print axioms LoopTop.without_hint
#print axioms LoopTop.last
#print axioms LoopTop.arrive_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
