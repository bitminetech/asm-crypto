import Proofs.BlsFastAggregateVerifyCached.X86Arguments

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect lea_word_effect load_word_effect)


open Crypto.Baseline (Address)

def entered (adx : Bool) (site : CallSite) (s : Cpu) :=
  step (site.call adx) (execute site.arguments s)

theorem Prepared.at_call {site : CallSite} {base : Address} {s t : Cpu} (h : Prepared site s t)
    (pc : s.rip = base + BitVec.ofNat 64 site.start) :
    t.rip = base + BitVec.ofNat 64 site.offset := by
  have fit : site.start + (site.offset - site.start) = site.offset := by cases site <;> decide
  rw [h.pc,pc,BitVec.add_assoc,← BitVec.ofNat_add,fit]

structure Entered (site : CallSite) (base : Address) (adx : Bool) (s t : Cpu) : Prop where
  pc : t.rip = site.target adx base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (site.offset + 5))
  live : t.ms = none
  df : t.flags.df = s.flags.df
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  fourth : t.regs.get .rcx = site.fourth s
  fifth : t.regs.get .r8 = site.fifth s
  rbx : t.regs.get .rbx = s.regs.get .rbx
  rbp : t.regs.get .rbp = s.regs.get .rbp
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14
  r15 : t.regs.get .r15 = s.regs.get .r15

theorem entered_effect (site : CallSite) (base : Address) (adx : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.start)
    (live : s.ms = none) (target : canonical (site.target adx base) = true) :
    Entered site base adx s (entered adx site s) := by
  have h := arguments_effect site s live
  rw [entered,call_effect adx site _ (h.at_call pc) h.live target]
  refine ⟨rfl,
    ?_,
    ?_,
    h.live,
    h.df,
    h.first,
    h.second,
    h.third,
    h.fourth,
    h.fifth,
    h.rbx,
    h.rbp,
    h.r12,
    h.r13,
    h.r14,
    h.r15⟩
  · simp [h.stack]
  · rw [h.memory,h.stack]

#print axioms Prepared.at_call
#print axioms entered_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
