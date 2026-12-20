import Proofs.BlsFastAggregateVerifyCached.X86Lookahead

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

variable (h : LocateAccess l msg dst base fast auth a) (p : LoopTop l msg base a keys n (i::j::tail) point c s) (ok : i < l.table.count)
    (valid : j < l.table.count)

include p in
theorem LoopTop.second_regs : Resident l msg a (n+1) (i::j::tail).length (second s) :=
  p.current.advance.test.peek

include p in
theorem LoopTop.hint_bases :
    inputAt (second s) ((second s).regs.get .rcx) = (l.table.input j).base ∧
    slotAt (second s) ((second s).regs.get .rcx) = (l.table.slot j).base := by
  rw [p.next_value]
  exact p.second_regs.bases p.data.table j

include p valid in
theorem LoopTop.hint_valid : l.table.reads j :=
  ⟨Table.member_of_drop (Table.drop_next p.progress),valid⟩

include h p valid in
theorem LoopTop.hint_granted :
    ∀ d ∈ (hintRows (second s)).flatten, Granted auth d := by
  have coverage := p.hint_valid valid
  intro d hit
  simp only [hintRows,p.hint_bases.1,p.hint_bases.2,p.second_regs.regs.cache,
    List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.strideRead
  · simpa using h.keyHint _ coverage 0 (by simp)
  · exact h.keyHint _ coverage 40 (by simp)
  · exact h.offsetRead
  · simpa using h.slotHint _ coverage 0 (by simp)
  · exact h.slotHint _ coverage 64 (by simp)
  · exact h.slotHint _ coverage 128 (by simp)
  · exact h.slotHint _ coverage 144 (by simp)

include h p ok valid in
theorem LoopTop.hint_path :
    LinkedReplay (locateFamily fast base) auth (second s) (record (second s).rip hintCode (hintRows (second s))) (hinted (second s)) := by
  have pos := p.second_pc h.entry.inputs.valid.table ok
  rw [if_pos valid] at pos
  exact hint_linked pos p.second_regs.live (h.entry.image (second s) p.data.effect)
    h.entry.code (p.hint_granted h valid)

include h p ok valid in
theorem LoopTop.hint_pair (q : LocateAccess l msg dst base fast right b) (u : LoopTop l msg base b keys n (i::j::tail) point d t)  :
    ∃ e, List.length e = 12 ∧
      LinkedReplay (locateFamily fast base) auth (second s) e (hinted (second s)) ∧
      LinkedReplay (locateFamily fast base) right (second t) e (hinted (second t)) := by
  have eq : (record (second s).rip hintCode (hintRows (second s))) = (record (second t).rip hintCode (hintRows (second t))) := by
    simp only [hintRows,p.hint_bases.1,p.hint_bases.2,u.hint_bases.1,u.hint_bases.2,
      p.second_regs.regs.cache,u.second_regs.regs.cache,p.second_pc h.entry.inputs.valid.table ok,
      u.second_pc h.entry.inputs.valid.table ok]

  refine ⟨_,rfl,p.hint_path h ok valid,?_⟩
  rw [eq]
  exact u.hint_path q ok valid

#print axioms LoopTop.second_regs
#print axioms LoopTop.hint_bases
#print axioms LoopTop.hint_valid
#print axioms LoopTop.hint_granted
#print axioms LoopTop.hint_path
#print axioms LoopTop.hint_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
