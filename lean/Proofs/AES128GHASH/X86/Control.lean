import Proofs.AES128GHASH.X86.BlockEffect

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def count (s : Cpu) : Val := s.regs.get .rcx

def emptyGate : List Instr :=
  [⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩, ⟨.jcc .e 164, 6⟩]

def fullGate : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.imm 16), 4⟩, ⟨.jcc .ae 33, 2⟩]

theorem gate_bytes :
    ((x86_64.filter fun (off, _) => 0x2b ≤ off && off < 0x34).map Prod.snd).mapM x86DecodeGhash = some emptyGate ∧
    ((x86_64.filter fun (off, _) => 0x34 ≤ off && off < 0x3a).map Prod.snd).mapM x86DecodeGhash = some fullGate :=
  by decide +kernel

structure GateFrame (s out : Cpu) : Prop where
  regs : out.regs = s.regs
  memory : out.mem = s.mem
  direction : out.flags.df = s.flags.df
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem empty_gate_effect (s : Cpu) (live : s.ms = none)
    (exitPC : canonical (s.rip + 173#64) = true) :
    let out := execute emptyGate s
    out.rip = (if count s = 0#64 then s.rip + 173#64 else s.rip + 9#64) ∧ GateFrame s out := by
  simp only [emptyGate, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .rcx .rcx live]
  have target : s.rip + 3#64 + 6#64 + 164#64 = s.rip + 173#64 := by
    simp only [BitVec.add_assoc]
    rfl
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 6#64 + 164#64) = true
    rwa [target])]
  refine ⟨?_, rfl, rfl, rfl, live⟩
  change (if _ then s.rip + 3#64 + 6#64 + 164#64 else s.rip + 3#64 + 6#64) = _
  rw [target, show s.rip + 3#64 + 6#64 = s.rip + 9#64 by rw [BitVec.add_assoc]; rfl]
  simp only [Cc.eval, Cpu.getReg, Value.trunc_q, Flags.logic, Flags.fromResult, Value.isZero,
    BitVec.and_self, beq_iff_eq, count]
  rfl

set_option maxRecDepth 8192 in
theorem full_gate_effect (s : Cpu) (live : s.ms = none)
    (longPC : canonical (s.rip + 39#64) = true) :
    let out := execute fullGate s
    out.rip = (if 16 ≤ (count s).toNat then s.rip + 39#64 else s.rip + 6#64) ∧ GateFrame s out := by
  simp only [fullGate, execute, List.foldl_cons, List.foldl_nil]
  rw [step_cmp_reg_imm .q .rcx 16 live]
  have target : s.rip + 4#64 + 2#64 + 33#64 = s.rip + 39#64 := by
    simp only [BitVec.add_assoc]
    rfl
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 4#64 + 2#64 + 33#64) = true
    rwa [target])]
  refine ⟨?_, rfl, rfl, rfl, live⟩
  change (if _ then s.rip + 4#64 + 2#64 + 33#64 else s.rip + 4#64 + 2#64) = _
  rw [target, show s.rip + 4#64 + 2#64 = s.rip + 6#64 by rw [BitVec.add_assoc]; rfl]
  simp only [Cc.eval, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, count]
  change (if !(decide ((s.regs.get .rcx).toNat < 16)) then s.rip + 39#64 else s.rip + 6#64) = _
  by_cases small : (s.regs.get .rcx).toNat < 16
  · simp [small, Nat.not_le.mpr small]
  · simp [small, Nat.le_of_not_gt small]

#print axioms empty_gate_effect
#print axioms full_gate_effect
end AES128GHASH.X86_64
