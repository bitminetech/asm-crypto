import Proofs.BlsFastAggregateVerifyCached.X86Dispatch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect lea_word_effect load_word_effect)

def CallSite.first : CallSite → Cpu → Val
  | .validate, s => s.regs.get .r14
  | .add, s => s.regs.get .rsp
  | .core, s => s.regs.get .rsp

def CallSite.second : CallSite → Cpu → Val
  | .validate, s => s.regs.get .rsp + 144#64
  | .add, s => s.regs.get .r15 + 56#64
  | .core, s => s.mem.readSize .q (s.regs.get .rsp+288#64)

def CallSite.third : CallSite → Cpu → Val
  | .validate, s => s.regs.get .rdx
  | .add, s => s.regs.get .rsp + 144#64
  | .core, s => s.mem.readSize .q (s.regs.get .rsp+296#64)

def CallSite.fourth : CallSite → Cpu → Val
  | .validate, s => s.regs.get .rcx
  | .add, s => s.regs.get .rcx
  | .core, s => s.regs.get .r13

def CallSite.fifth : CallSite → Cpu → Val
  | .validate, s => s.regs.get .r8
  | .add, s => s.regs.get .r8
  | .core, s => s.mem.readSize .q (s.regs.get .rsp+304#64)

structure Prepared (site : CallSite) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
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

theorem arguments_effect (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared site s (execute site.arguments s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments,execute,List.foldl_cons,List.foldl_nil,
      move_effect,lea_word_effect,load_word_effect] <;>
    constructor <;> simp (config := {decide := true}) [CallSite.first,CallSite.second,CallSite.third,CallSite.fourth,CallSite.fifth,
    CallSite.start,CallSite.offset,live,Regs.get_set_ne,BitVec.add_assoc]

#print axioms arguments_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
