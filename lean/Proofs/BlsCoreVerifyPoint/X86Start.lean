import Proofs.BlsCoreVerifyPoint.X86WordReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

namespace Crypto.BlsCoreVerifyPoint.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

open Crypto.BlsCoreVerifyPoint.Image

open Crypto.BlsCoreVerifyPoint.Image

inductive Chunk where
  | key | generator | one

def Chunk.setup : Chunk → List Instr
  | .key => startKey
  | .generator => startGenerator
  | .one => startOne

def Chunk.start : Chunk → Nat
  | .key => 87
  | .generator => 406
  | .one => 588

def Chunk.body : Chunk → Nat
  | .key => 97
  | .generator => 420
  | .one => 599

def Chunk.finish : Chunk → Nat
  | .key => 349
  | .generator => 588
  | .one => 645

def Chunk.words : Chunk → Nat
  | .key => 18
  | .generator => 12
  | .one => 6

def Chunk.shift : Chunk → Nat
  | .key => 440
  | .generator => 8
  | .one => 104

def Chunk.input : Chunk → Val → Cpu → Val
  | .key => fun _ s => s.regs.get .rbx
  | .generator => fun base _ => base + 22696#64
  | .one => fun base _ => base + 22264#64


def Chunk.output (c : Chunk) (s : Cpu) : Val := s.regs.get .r13 + BitVec.ofNat 64 c.shift

theorem setup_checked (fast : Bool) (c : Chunk) :
    checkFragment fast c.start c.setup = true := by
  cases fast <;> cases c <;> decide +kernel

structure Started (base : Val) (c : Chunk) (s t : Cpu) : Prop where
  src : t.regs.get .rcx = c.input base s
  dst : t.regs.get .rdx = c.output s
  mem : t.mem = s.mem
  pc : t.rip = base + BitVec.ofNat 64 c.body
  stack : t.regs.get .rsp = s.regs.get .rsp
  key : t.regs.get .rbx = s.regs.get .rbx
  msg : t.regs.get .rbp = s.regs.get .rbp
  sig : t.regs.get .r12 = s.regs.get .r12
  work : t.regs.get .r13 = s.regs.get .r13
  valid : t.regs.get .r14 = s.regs.get .r14
  live : t.ms = none

private theorem start_lea (s : Cpu) (dst base : GPR) (v : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst (fromReg base v),n⟩ s =
      {s with regs := s.regs.set dst (s.regs.get base + v),rip := s.rip + BitVec.ofNat 64 n} :=
  Crypto.Poly1305.X86_64.lea_word_effect s dst base v n live

private theorem start_literal (s : Cpu) (dst : GPR) (v : Val) (live : s.ms = none) :
    step ⟨.lea .q dst {ripRel := true,disp := v},7⟩ s =
      {s with regs := s.regs.set dst (s.rip+7#64+v),rip := s.rip+7#64} := by
  simp [step,Cpu.stopped,live,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView]


theorem setup_effect (base : Val) (c : Chunk) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 c.start) :
    Started base c s (execute c.setup s) := by
  cases c <;>
    simp (disch := exact live) only [Chunk.setup,startKey,startGenerator,startOne,execute,
      List.foldl_cons,List.foldl_nil,start_lea,start_literal] <;>
    constructor <;>
    simp (config := {decide := true}) [Chunk.input,Chunk.output,Chunk.shift,Chunk.body,pc,
      live,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

#print axioms setup_checked
#print axioms setup_effect

end Crypto.BlsCoreVerifyPoint.X86_64
