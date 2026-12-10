import Proofs.BlsG1InSubgroup.RISCVWrapperCalls

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvBetaDelta)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core)
open Crypto.Poly1305.RISCV64 (Op scalar execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def copy (dst src : Reg) : Op := scalar (.add dst 0 src) 2

private def add (dst src : Reg) (offset : Addr) (width : Nat) : Op :=
  scalar (.addi dst src offset) width

structure FieldSite where
  start : Nat
  offset : Addr
  left : Addr → CPU → Addr
  right : Addr → CPU → Addr
  output : CPU → Addr
  operations : List Op

private def stack (offset : Addr) (s : CPU) : Addr := s.reg 2 + offset
private def input (offset : Addr) (s : CPU) : Addr := s.reg 9 + offset

def fieldSite (i : Fin 10) : FieldSite :=
  match i.val with
  | 0 => ⟨44, 120, fun _ => stack 96, fun _ => stack 96, stack 144,
      [add 10 2 96 2, add 11 2 96 2, add 12 2 144 2]⟩
  | 1 => ⟨48, 130, fun _ => input 96, fun _ => input 96, stack 192,
      [add 10 9 96 4, add 11 9 96 4, add 12 2 192 2]⟩
  | 2 => ⟨52, 144, fun _ => input 0, fun base _ => base + BitVec.ofInt 64 riscvBetaDelta, stack 240,
      [copy 10 9, scalar (.auipc 11 36864) 4, add 11 11 (-50#64) 4, add 12 2 240 2]⟩
  | 3 => ⟨57, 160, fun _ => stack 240, fun _ => stack 144, stack 288,
      [add 10 2 240 2, add 11 2 144 2, add 12 2 288 2]⟩
  | 4 => ⟨61, 170, fun _ => stack 0, fun _ => stack 192, stack 240,
      [copy 10 2, add 11 2 192 2, add 12 2 240 2]⟩
  | 5 => ⟨79, 226, fun _ => stack 144, fun _ => stack 96, stack 240,
      [add 10 2 144 2, add 11 2 96 2, add 12 2 240 2]⟩
  | 6 => ⟨83, 236, fun _ => stack 192, fun _ => input 96, stack 144,
      [add 10 2 192 2, add 11 9 96 4, add 12 2 144 2]⟩
  | 7 => ⟨87, 248, fun _ => input 48, fun _ => stack 240, stack 192,
      [add 10 9 48 4, add 11 2 240 2, add 12 2 192 2]⟩
  | 8 => ⟨91, 260, fun _ => stack 48, fun _ => stack 144, stack 240,
      [add 10 2 48 2, add 11 2 144 2, add 12 2 240 2]⟩
  | _ => ⟨95, 270, fun _ => stack 192, fun _ => stack 240, stack 144,
      [add 10 2 192 2, add 11 2 240 2, add 12 2 144 2]⟩

def fieldArguments (i : Fin 10) : List Crypto.AES128CTR.RISCV64.Op :=
  wrapperSpan (fieldSite i).start (fieldSite i).operations.length

theorem field_arguments_code (i : Fin 10) :
    fieldArguments i = (fieldSite i).operations.map .core := by
  fin_cases i <;> decide +kernel

structure FieldArguments (i : Fin 10) (base : Addr) (s out : CPU) : Prop where
  left : out.reg 10 = (fieldSite i).left base s
  right : out.reg 11 = (fieldSite i).right base s
  output : out.reg 12 = (fieldSite i).output s
  stack : out.reg 2 = s.reg 2
  memory : out.mem = s.mem

theorem field_arguments (i : Fin 10) (base : Addr) (s : CPU)
    (pc : s.pc = base + (fieldSite i).offset) :
    FieldArguments i base s (runDecoded (fieldArguments i) s) := by
  rw [field_arguments_code, run_core]
  fin_cases i <;> constructor <;> simp (config := {decide := true}) [
    fieldSite, stack, input, execute, copy, add, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, riscvBetaDelta, BitVec.add_assoc, pc]

#print axioms field_arguments

end Crypto.BlsG1InSubgroup.RISCV64
