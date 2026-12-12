import Models.BlsFp2MulNrStandardImage
import Proofs.BlsFp2Add.X86Entry
import Proofs.BlsFpSub.X86StandardEqual

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.X86_64 (decodeChunk flow)
open Crypto.BlsFp2Add.X86_64 (move move_effect lea_reg)
open Crypto.ChaCha20.X86_64 (execute fromReg)

def keepPointers : List Instr :=
  [move .rbx .rdi, move .r12 .rsi, ⟨.lea .q .rbp (fromReg .rdi 48#64), 4⟩,
   move .rsi .rbp, move .rdx .r12]

def remembered (s : Cpu) : Cpu :=
  let r0 := s.regs.set .rbx (s.regs.get .rdi)
  let r1 := r0.set .r12 (s.regs.get .rsi)
  let r2 := r1.set .rbp (s.regs.get .rdi + 48#64)
  let r3 := r2.set .rsi (s.regs.get .rdi + 48#64)
  {s with regs := r3.set .rdx (s.regs.get .rsi), rip := s.rip + 16#64}

def args : List Instr :=
  [⟨.lea .q .rdi (fromReg .rbx 0), 3⟩,
   ⟨.lea .q .rsi (fromReg .rbp 0), 4⟩,
   ⟨.lea .q .rdx (fromReg .r12 48#64), 5⟩]

def withArguments (s : Cpu) : Cpu :=
  let r0 := s.regs.set .rdi (s.regs.get .rbx)
  let r1 := r0.set .rsi (s.regs.get .rbp)
  {s with regs := r1.set .rdx (s.regs.get .r12 + 48#64), rip := s.rip + 12#64}

theorem remember_effect (s : Cpu) (live : s.ms = none) :
    execute keepPointers s = remembered s := by
  simp (config := {decide := true}) [keepPointers, remembered, execute, move_effect, lea_reg,
    live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem args_effect (s : Cpu) (live : s.ms = none) :
    execute args s = withArguments s := by
  simp (config := {decide := true}) [args, withArguments, execute, lea_reg, live,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

def enter : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩] ++
    keepPointers

def leave : List Instr :=
  [⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def bytes (sha : Bool) := if sha then Image.x86ShaInstructions else Image.x86Instructions

def scalarDelta (sha hi : Bool) :=
  if hi then (if sha then Image.x86ShaAddDelta else Image.x86AddDelta)
  else (if sha then Image.x86ShaSubDelta else Image.x86SubDelta)

def branch (sha hi : Bool) (off : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (scalarDelta sha hi - off - 5))), 5⟩

def code (sha : Bool) : List Instr :=
  enter ++ [branch sha false 20] ++ args ++ [branch sha true 37] ++ leave

theorem exact_code (sha : Bool) : (bytes sha).mapM decodeChunk = some (code sha) := by
  cases sha <;> decide +kernel

end Crypto.BlsFp2MulNrStandard.X86_64
