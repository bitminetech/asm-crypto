import Proofs.BlsG2Compress.X86ADXProgram
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def Callee.base (r : Callee) (root : Val) : Val := root + BitVec.ofInt 64 r.delta

def Callee.resume (r : Callee) (root : Val) : Val := root + BitVec.ofNat 64 (r.offset + 5)

def Callee.first : Callee → Cpu → Val
  | .affine => fun s => s.regs.get .rbx
  | .toHigh => fun s => s.regs.get .rsp + 48#64
  | .toLow => fun s => s.regs.get .rsp
  | .signBit => fun s => s.regs.get .rsp + 96#64

def Callee.second : Callee → Cpu → Val
  | .affine => fun s => s.regs.get .rsp
  | .toHigh => fun s => s.regs.get .rbp
  | .toLow => fun s => s.regs.get .rbp + 48#64
  | .signBit => fun s => s.regs.get .rsp + 192#64

def Callee.argumentBytes (child : Callee) : Nat := (child.arguments.map Instr.len).sum

def prepared (child : Callee) (s : Cpu) := execute child.arguments s

def entered (child : Callee) (s : Cpu) := step child.call (prepared child s)

structure Prepared (child : Callee) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = child.first s
  second : t.regs.get .rsi = child.second s
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  flags : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 child.argumentBytes

set_option maxRecDepth 17500 in
set_option maxHeartbeats 6500000 in
theorem prepare_effect (child : Callee) (s : Cpu) (live : s.ms = none) : Prepared child s (prepared child s) := by
  cases child <;> constructor <;>
    simp (config := {decide := true}) [Callee.arguments, Callee.argumentBytes, prepared, Callee.first, Callee.second,
      execute, lea_reg, Regs.get_set_same, Regs.get_set_ne, live, BitVec.ofNat_add, BitVec.add_assoc]

structure Entered (root : Val) (child : Callee) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = child.first s
  second : t.regs.get .rsi = child.second s
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  flags : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (child.resume root)
  live : t.ms = none
  pc : t.rip = child.base root

set_option maxRecDepth 17500 in
set_option maxHeartbeats 6500000 in
theorem enter_effect (child : Callee) (root : Val) (s : Cpu)
    (pc : s.rip = root + BitVec.ofNat 64 (child.offset - child.argumentBytes))
    (live : s.ms = none) (target : canonical (child.base root) = true) : Entered root child s (entered child s) := by
  have args := prepare_effect child s live
  have complete : child.offset - child.argumentBytes + child.argumentBytes = child.offset := by cases child <;> decide
  have atCall : (prepared child s).rip = root + BitVec.ofNat 64 child.offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, complete]
  have receiver : (prepared child s).rip + 5#64 + BitVec.ofInt 64 (child.delta-child.offset-5) = child.base root := by
    rw [atCall, Callee.base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_natCast]
    rw [show 5#64 = BitVec.ofInt 64 5 from rfl, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have link : (prepared child s).rip+5#64 = child.resume root := by
    rw [atCall, Callee.resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalPC : canonical ((prepared child s).rip+5#64 + BitVec.ofInt 64 (child.delta-child.offset-5)) = true :=
    receiver ▸ target
  unfold entered Callee.call
  rw [step_call_rel _ args.live canonicalPC]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, args.live, receiver⟩ <;>
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, args.first, args.second,
      args.input, args.output, args.flags, args.stack, args.memory, link]

end Crypto.BlsG2Compress.X86_64.ADX
