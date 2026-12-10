import Proofs.BlsG1InSubgroup.X86FieldArguments
import Proofs.BlsG1Double.X86StandardSelect

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Double.Standard.X86_64 (testWord fold_effect reduceOne)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

inductive Probe
  | inputZ
  | productZ
  | sum

def Probe.start : Probe → Nat
  | .inputZ => 23
  | .productZ => 124
  | .sum => 561

def Probe.width : Probe → Nat
  | .inputZ => 4
  | .productZ => 5
  | .sum => 8

def Probe.source : Probe → GPR
  | .inputZ => .rbx
  | _ => .rsp

def Probe.offset : Probe → Val
  | .sum => 144#64
  | _ => 96#64

def Probe.head (p : Probe) : List Instr :=
  [⟨.lea .q .rcx (fromReg p.source p.offset), p.width⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def Probe.code (p : Probe) : List Instr := p.head ++ (List.replicate 6 testWord).flatten

theorem Probe.decoded (p : Probe) (adx : Bool) :
    (p.code.foldl (fun (ok,off) op => (ok && decide (wrapperAt adx off = some op),off+op.len))
      (true,p.start)) = (true,p.start + p.width + 44) := by
  cases p <;> cases adx <;> decide +kernel

private theorem head_effect (p : Probe) (s : Cpu) (live : s.ms = none) :
    execute p.head s = {s with
      regs := (s.regs.set .rcx (s.regs.get p.source + p.offset)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + BitVec.ofNat 64 p.width + 2#64 } := by
  have lea : step ⟨.lea .q .rcx (fromReg p.source p.offset), p.width⟩ s =
      {s with
        regs := s.regs.set .rcx (s.regs.get p.source + p.offset)
        rip := s.rip + BitVec.ofNat 64 p.width} := by
    simp [step,live,Cpu.stopped,fromReg,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q,BitVec.add_comm]
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
    (step ⟨.lea .q .rcx (fromReg p.source p.offset), p.width⟩ s) = _
  rw [lea,step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView,Value.trunc,BitVec.add_assoc]

structure ProbeEffect (p : Probe) (s t : Cpu) : Prop where
  reduced : t.regs.get .rax = (readLimbs s.mem (s.regs.get p.source + p.offset)).orReduce
  memory : t.mem = s.mem
  saved (r : GPR) (otherA : r ≠ .rax) (otherC : r ≠ .rcx) : t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 p.width + 44#64

theorem Probe.effect (p : Probe) (s : Cpu) (live : s.ms = none) :
    ProbeEffect p s (execute p.code s) := by
  constructor
  · simp (config := {decide := true}) [Probe.code,execute_append,head_effect _ _ live,fold_effect,
      reduceOne,Regs.get_set_same,Regs.get_set_ne,readLimbs,Words.orReduce,BitVec.add_assoc,BitVec.or_assoc,live]
  · simp [Probe.code,execute_append,head_effect _ _ live,fold_effect,live]
  · intro r otherA otherC
    simp [Probe.code,execute_append,head_effect _ _ live,fold_effect,live,
      Regs.get_set_ne,Ne.symm otherA,Ne.symm otherC]
  · simp [Probe.code,execute_append,head_effect _ _ live,fold_effect,live]
  · simp [Probe.code,execute_append,head_effect _ _ live,fold_effect,live,BitVec.add_assoc]

#print axioms Probe.decoded
#print axioms Probe.effect

end Crypto.BlsG1InSubgroup.X86_64
