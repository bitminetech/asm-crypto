import Proofs.BlsFpFromBytes64.X86Invocation
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

inductive Stage where
  | low
  | high
  | sum

def Stage.arguments : Stage → List Instr
  | .low => lowArguments
  | .high => highArguments
  | .sum => addArguments

def Stage.setupOffset : Stage → Nat
  | .low => 149
  | .high => 170
  | .sum => 191

def Stage.callOffset : Stage → Nat
  | .low => 165
  | .high => 186
  | .sum => 203

def Stage.callee : Stage → Image
  | .low | .high => .mul
  | .sum => .add

def Stage.delta : Stage → Int
  | .low | .high => x86MulDelta
  | .sum => x86AddDelta

def Stage.call (i : Stage) : Instr := callAt i.delta i.callOffset

def Stage.values (i : Stage) (base : Val) (s : Cpu) : Val × Val × Val :=
  match i with
  | .low => (s.regs.get .rsp + 96#64, s.regs.get .rsp, (tableRegion base .radixSquared).base)
  | .high => (s.regs.get .rsp, s.regs.get .rsp + 48#64, (tableRegion base .radixCubed).base)
  | .sum => (s.regs.get .rbx, s.regs.get .rsp + 96#64, s.regs.get .rsp)

structure Prepared (stage : Stage) (base : Val) (s t : Cpu) : Prop where
  output : t.regs.get .rdi = (stage.values base s).1
  left : t.regs.get .rsi = (stage.values base s).2.1
  right : t.regs.get .rdx = (stage.values base s).2.2
  stack : t.regs.get .rsp = s.regs.get .rsp
  saved : t.regs.get .rbx = s.regs.get .rbx
  pc : t.rip = base + BitVec.ofNat 64 stage.callOffset
  live : t.ms = s.ms
  memory : t.mem = s.mem

theorem pool_pointer_effect (s : Cpu) (delta : Int) (next : Nat) (live : s.ms = none) :
    step (poolPointer delta next) s = { s with
      regs := s.regs.set .rdx (s.rip + 7#64 + BitVec.ofInt 64 (delta - next))
      rip := s.rip + 7#64 } := by
  rw [poolPointer, step_lea _ _ _ live]
  all_goals simp [Ea.addr, Ea.offset, Value.writeView_q, Ea.lock]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem prepare (i : Stage) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 i.setupOffset) :
    Prepared i base s (execute i.arguments s) := by
  cases i with
  | low =>
    change Prepared .low base s (execute [leaWord .rdi .rsp 96 5, leaWord .rsi .rsp 0 4,
      poolPointer x86RadixSquaredDelta 165] s)
    constructor <;>
      simp (config := {decide := true}) [execute, lea_word_effect, pool_pointer_effect, Stage.values,
        Stage.setupOffset, Stage.callOffset, tableRegion, live, pc, Regs.get_set_same, Regs.get_set_ne,
        BitVec.add_assoc, BitVec.reduceAdd]
  | high =>
    change Prepared .high base s (execute [leaWord .rdi .rsp 0 4, leaWord .rsi .rsp 48 5,
      poolPointer x86RadixCubedDelta 186] s)
    constructor <;>
      simp (config := {decide := true}) [execute, lea_word_effect, pool_pointer_effect, Stage.values,
        Stage.setupOffset, Stage.callOffset, tableRegion, live, pc, Regs.get_set_same, Regs.get_set_ne,
        BitVec.add_assoc, BitVec.reduceAdd]
  | sum =>
    change Prepared .sum base s (execute [leaWord .rdi .rbx 0 3, leaWord .rsi .rsp 96 5,
      leaWord .rdx .rsp 0 4] s)
    constructor <;>
      simp (config := {decide := true}) [execute, lea_word_effect, Stage.values, Stage.setupOffset,
        Stage.callOffset, live, pc, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.BlsFpFromBytes64.X86_64
