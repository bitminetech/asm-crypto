import Proofs.BlsFpPow.RISCVStandardPurePath

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.Keccak256 (byteLength)

def tableInit : List Op :=
  [.core (scalar (.addi 20 2 144#64) 4), .core (scalar (.addi 19 0 2#64) 2)]

def tableArgs : List Op :=
  [.core (scalar (.addi 10 20 (-48#64)) 4), .core (scalar (.addi 11 2 96#64) 2), .core (scalar (.add 12 0 20) 2)]

def tableAdvance : List Op :=
  [.core (scalar (.addi 20 20 48#64) 4), .core (scalar (.addi 19 19 1#64) 2), .core (scalar (.addi 5 0 16#64) 2)]

def tableJump : Op := .core (scalar (.branch .ltu 19 5 (-20#64)) 4)

def tableLatch : List Op := tableAdvance ++ [tableJump]

def scanInit : Op := .core (scalar (.addi 19 0 95#64) 4)

set_option maxRecDepth 16000 in
theorem table_layout :
    (addresses tableInit 122).map parse = tableInit.map some ∧
      (addresses tableArgs 128).map parse = tableArgs.map some ∧
      (addresses tableLatch 140).map parse = tableLatch.map some ∧ parse 152 = some scanInit := by
  decide +kernel

theorem table_init_linear : ∀ op ∈ tableInit, FetchLinear op := by
  intro op member
  simp only [tableInit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem table_args_linear : ∀ op ∈ tableArgs, FetchLinear op := by
  intro op member
  simp only [tableArgs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem table_advance_linear : ∀ op ∈ tableAdvance, FetchLinear op := by
  intro op member
  simp only [tableAdvance, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem table_jump_fetch : FetchOnly tableJump := ⟨fun _ => rfl, by decide⟩

theorem scan_init_fetch : FetchLinear scanInit := ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

def tableAddress (s : CPU) (n : Nat) : Addr := s.reg 2#5 + BitVec.ofNat 64 (48 * (n + 1))

structure TableReady (s out : CPU) : Prop where
  cursor : out.reg 20#5 = tableAddress s 2
  counter : out.reg 19#5 = 2#64
  pc : out.pc = s.pc + 6#64
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 9#5 = s.reg 9#5
  exponent : out.reg 18#5 = s.reg 18#5

macro "table_fields" : tactic =>
  `(tactic| simp (config := {decide := true}) [execute, tableInit, tableArgs, tableAdvance, scanInit,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.CPU.reg, Vector.getElem_set, tableAddress, BitVec.add_assoc,
    BitVec.sub_eq_add_neg])

theorem table_init_effect (s : CPU) : TableReady s (execute tableInit s) := by
  constructor <;> table_fields

structure TableArguments (s out : CPU) : Prop where
  dest : out.reg 12#5 = s.reg 20#5
  left : out.reg 10#5 = s.reg 20#5 - 48#64
  right : out.reg 11#5 = s.reg 2#5 + 96#64
  pc : out.pc = s.pc + 8#64
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 9#5 = s.reg 9#5
  exponent : out.reg 18#5 = s.reg 18#5
  counter : out.reg 19#5 = s.reg 19#5
  cursor : out.reg 20#5 = s.reg 20#5

theorem table_args_effect (s : CPU) : TableArguments s (execute tableArgs s) := by
  constructor <;> table_fields

structure Advance (s out : CPU) : Prop where
  cursor : out.reg 20#5 = s.reg 20#5 + 48#64
  counter : out.reg 19#5 = s.reg 19#5 + 1#64
  compare : out.reg 5#5 = 16#64
  pc : out.pc = s.pc + 8#64
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 9#5 = s.reg 9#5
  exponent : out.reg 18#5 = s.reg 18#5

theorem table_advance_effect (s : CPU) : Advance s (execute tableAdvance s) := by
  constructor <;> table_fields

end Crypto.BlsFpPow.RISCV64.Standard
