import Proofs.BlsMillerLoop.X86Effects
import Proofs.BlsMillerLoop.Transfer
import Proofs.BlsFp12CyclotomicPow.X86Copy

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed observations Grants)

def width (sq : Bool) := if sq then 5 else 8

def origin (s : Cpu) (sq : Bool) := s.regs.get .r13 + (if sq then 0#64 else 288#64)

theorem body_effect (s : Cpu) (b : Bool) (live : s.ms = none) :
    let t := execute (copyBody b) s
    t.mem = s.mem.writeSize .q (s.regs.get .rbx + s.regs.get .rax)
        (s.mem.readSize .q ((origin s b + s.regs.get .rax))) ∧
    t.rip = s.rip + BitVec.ofNat 64 (width b + 14) ∧ t.ms = none ∧
    t.regs.get .rax = s.regs.get .rax + 8#64 ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r) ∧
    t.flags.zf = decide (s.regs.get .rax + 8#64 = 576#64) := by
  simp only [copyBody, execute, Crypto.KzgBitReversal.X86_64.immediate, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rcx _ live rfl, step_mov_mem_reg .q _ .rcx (by exact live) rfl,
    step_add_reg_op .q .rax false (.imm 8#64) (by exact live) rfl, step_cmp_reg_imm _ _ _ (by exact live)]
  simp (config := {decide := true}) [Cpu.getReg, Ea.addr, Ea.offset, width, origin, BitVec.add_comm (s.regs.get .rax) (if b then 0#64 else 288#64), Value.writeView_q,
    Regs.get_set_ne, live, BitVec.add_assoc, BitVec.ofNat_add, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Scale.toVal, Flags.addResult, Cpu.readOperand, Value.trunc_q]
  constructor
  · intro r h k
    simp [Regs.get_set_ne, Ne.symm h, Ne.symm k]
  · generalize s.regs.get .rax = a
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact (show ∀ v : BitVec 64, v + 8#64 - 576#64 = 0#64 ↔ v + 8#64 = 576#64 by intro v; exact ⟨fun e => (BitVec.sub_add_cancel (v+8#64) 576#64).symm.trans (by rw [e,BitVec.zero_add]),fun e => by rw [e,BitVec.sub_self]⟩) a

def indexedTrace (b : Bool) (pc src dst i : Val) : List Event :=
  let q := pc + BitVec.ofNat 64 (width b)
  [(pc, ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, index := some .rax,disp := if b then 0 else 288}), width b⟩, [⟨false, src + i, 8⟩]),
   (q, ⟨.mov .q (.mem {base := some .rbx, index := some .rax}) (.reg .rcx), 4⟩, [⟨true,dst + i,8⟩]),
   (q + 4#64, Crypto.KzgBitReversal.X86_64.immediate .add .rax 8#64, []),
   (q + 8#64, ⟨.bin .cmp .q (.reg .rax) (.imm 576#64), 6⟩, [])]

theorem body_seen (s : Cpu) (b : Bool) (live : s.ms = none) :
    observations (copyBody b) s = indexedTrace b s.rip (origin s b) (s.regs.get .rbx) (s.regs.get .rax) := by
  simp only [copyBody, observations, Crypto.KzgBitReversal.X86_64.immediate]
  rw [step_mov_reg_mem .q .rcx _ live rfl, step_mov_mem_reg .q _ .rcx (by exact live) rfl,
    step_add_reg_op .q .rax false (.imm 8#64) (by exact live) rfl]
  simp (config := {decide := true}) [indexedTrace, observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.KzgBitReversal.X86_64.immediate, Ea.addr, Ea.offset, width, origin, BitVec.add_comm (s.regs.get .rax) (if b then 0#64 else 288#64), Scale.toVal, Regs.get_set_ne, BitVec.add_assoc]

theorem body_grants (s : Cpu) (b : Bool) (a : Authority) (live : s.ms = none)
    (read : ∀ j < 8, let p := (origin s b + s.regs.get .rax) + BitVec.ofNat 64 j
                     canonical p = true ∧ a.readable p)
    (write : ∀ j < 8, let p := s.regs.get .rbx + s.regs.get .rax + BitVec.ofNat 64 j
                      canonical p = true ∧ a.writable p) :
    Grants a (copyBody b) s := by
  unfold copyBody
  refine ⟨⟨[⟨false, (origin s b + s.regs.get .rax), 8⟩], ?_, ?_⟩,
    ⟨[⟨true, s.regs.get .rbx + s.regs.get .rax, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · simp [BitVec.add_assoc, observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, origin, BitVec.add_comm (s.regs.get .rax) (if b then 0#64 else 288#64), Scale.toVal]
  · intro e h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact read j hj
  · rw [step_mov_reg_mem .q .rcx _ live rfl]
    simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_ne]
  · intro e h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    exact write j hj

#print axioms body_effect
#print axioms body_seen
#print axioms body_grants

end Crypto.BlsMillerLoop.X86_64
