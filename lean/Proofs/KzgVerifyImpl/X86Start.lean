import Proofs.KzgVerifyImpl.X86Arrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.VerifyImpl.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

open Crypto.KzgVerifyImpl.Image

open Crypto.KzgVerifyImpl.Image

inductive Chunk where
  | key | generator | one | h | realH | q | realQ
  deriving DecidableEq

def Chunk.setup : Chunk → List Instr
  | .key => startKey
  | .generator => startGenerator
  | .one => startOne
  | .h => startTwist 350 152
  | .realH => startReal 703 344
  | .q => startTwist 1137 584
  | .realQ => startReal 1490 776

def Chunk.start : Chunk → Nat
  | .key => 833
  | .generator => 68
  | .one => 250
  | .h => 350
  | .realH => 703
  | .q => 1137
  | .realQ => 1490

def Chunk.body : Chunk → Nat
  | .key => 847
  | .generator => 82
  | .one => 261
  | .h => 367
  | .realH => 717
  | .q => 1154
  | .realQ => 1504

def Chunk.finish : Chunk → Nat
  | .key => 1099
  | .generator => 250
  | .one => 307
  | .h => 703
  | .realH => 763
  | .q => 1490
  | .realQ => 1550

def Chunk.words : Chunk → Nat
  | .key => 18
  | .generator => 12
  | .one => 6
  | .h => 24
  | .realH => 6
  | .q => 24
  | .realQ => 6

def Chunk.shift : Chunk → Nat
  | .key => 440
  | .generator => 8
  | .one => 104
  | .h => 152
  | .realH => 344
  | .q => 584
  | .realQ => 776

def Chunk.input : Chunk → Val → Cpu → Val
  | .key => fun _ s => s.regs.get .rbp + 144#64
  | .generator => fun base _ => base + 11592#64
  | .one => fun base _ => base + 11160#64
  | .h => fun base _ => base + 11400#64
  | .realH => fun base _ => base + 11160#64
  | .q => fun base _ => base + 11400#64
  | .realQ => fun base _ => base + 11160#64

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
    simp (disch := exact live) only [Chunk.setup,startKey,startGenerator,startOne,startTwist,startReal,lea,literal,execute,
      List.foldl_cons,List.foldl_nil,start_lea,start_literal] <;>
    constructor <;>
    simp (config := {decide := true}) [Chunk.input,Chunk.output,Chunk.shift,Chunk.body,pc,
      live,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

#print axioms setup_checked
#print axioms setup_effect

end Crypto.Kzg.VerifyImpl.X86_64
