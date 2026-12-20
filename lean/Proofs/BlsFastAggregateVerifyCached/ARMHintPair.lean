import Proofs.BlsFastAggregateVerifyCached.ARMLookahead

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
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

variable (h : LocateAccess l msg dst base a) (p : LoopTop l msg base fast a keys n (i::j::tail) point c s) (ok : i < l.table.count)
    (valid : j < l.table.count)

include p in
theorem LoopTop.second_regs : Resident l msg fast a (n+1) (i::j::tail).length (second s) :=
  p.current.advance.test.peek

include p in
theorem LoopTop.hint_bases :
    inputAt (second s) ((second s).readReg64 .x11) = (l.table.input j).base ∧
    slotAt (second s) ((second s).readReg64 .x11) = (l.table.slot j).base := by
  rw [p.next_value]
  exact p.second_regs.bases p.data.table j

include p valid in
theorem LoopTop.hint_valid : l.table.reads j :=
  ⟨Table.member_of_drop (Table.drop_next p.progress),valid⟩

include p valid in
theorem LoopTop.prefetch_addresses :
    l.table.reads j ∧
    (keyState (second s)).readReg64 .x13 = (l.table.input j).base ∧
    (slotState (Wrapper.beforeSlot (second s))).readReg64 .x13 = (l.table.slot j).base :=
  ⟨p.hint_valid valid,(Wrapper.hint_addresses _).1.trans p.hint_bases.1,
    (Wrapper.hint_addresses _).2.trans p.hint_bases.2⟩

include h p ok valid in
theorem LoopTop.hint_path :
    LinkedExecution (imageAt base) (second s) (Wrapper.hintEvents (second s)) (hinted (second s)) := by
  have pos := p.second_pc h.entry.inputs.valid.table ok
  rw [if_pos valid] at pos
  apply Wrapper.hint_path _ pos p.second_regs.live (h.entry.image (second s) p.data.effect)
  · rw [p.second_regs.regs.cache]
    exact p.data.effect.access.reads _ _ h.strideRead
  · rw [p.second_regs.regs.cache]
    exact p.data.effect.access.reads _ _ h.offsetRead

include h p ok valid in
theorem LoopTop.hint_pair (q : LocateAccess l msg dst base b) (u : LoopTop l msg base fast b keys n (i::j::tail) point d t) (same : a.sp = b.sp) :
    ∃ e, List.length e = 12 ∧
      LinkedExecution (imageAt base) (second s) e (hinted (second s)) ∧
      LinkedExecution (imageAt base) (second t) e (hinted (second t)) := by
  have eq : (Wrapper.hintEvents (second s)) = (Wrapper.hintEvents (second t)) := by
    apply Wrapper.hint_equal
    · rw [p.second_pc h.entry.inputs.valid.table ok,u.second_pc h.entry.inputs.valid.table ok]
    · rw [p.second_regs.sp,u.second_regs.sp]
      simp only [Stack.body,stack,same]
    · rw [p.second_regs.regs.cache,u.second_regs.regs.cache]

  refine ⟨_,rfl,p.hint_path h ok valid,?_⟩
  rw [eq]
  exact u.hint_path q ok valid

#print axioms LoopTop.second_regs
#print axioms LoopTop.hint_bases
#print axioms LoopTop.hint_valid
#print axioms LoopTop.prefetch_addresses
#print axioms LoopTop.hint_path
#print axioms LoopTop.hint_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
