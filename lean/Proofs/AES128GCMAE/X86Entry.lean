import Proofs.AES128GCMAE.X86Guard
import Proofs.AES128CTR.X86CtrXorLeaf

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (encrypt4_pushes_outside)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state move move_effect
  loadWord load_word_effect immediate immediate_effect)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase)

def wrapperPC (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset
def wrapperStack (s : Cpu) : Val := callerStack s 824#64
def wrapperInputCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdx + 16#64)
def wrapperOutputCapacity (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .r8)

def wrapperReadCode : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx, move .r14 .r8,
    immediate .rax 1#64, loadWord .r15 .r12 16#64 5, loadWord .rcx .r14 0#64 3]

def wrapperEnter (s : Cpu) : Cpu := execute (callerEnter 824#64 7) s
def wrapperRead (s : Cpu) : Cpu := execute wrapperReadCode (wrapperEnter s)
def wrapperGuard (s : Cpu) : Cpu := runGuard (wrapperRead s)

theorem wrapper_entry_code_bound :
    (instructions.take 7).mapM decodeChunk = some (callerEnter 824#64 7) ∧
    ((instructions.drop 7).take 8).mapM decodeChunk = some wrapperReadCode ∧
    (instructions.drop (instructions.length - 8)).mapM decodeChunk = some (returnCode 824#64 7) := by
  decide +kernel

theorem wrapper_pc_plus (base : Val) (offset bytes : Nat) :
    wrapperPC base offset + BitVec.ofNat 64 bytes = wrapperPC base (offset + bytes) := by
  rw [wrapperPC, wrapperPC, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem wrapper_read_code_effect (s : Cpu) (live : s.ms = none) :
    let out := execute wrapperReadCode s
    out.regs = (((((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)).set
      .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8)).set .rax 1#64).set .r15 (wrapperInputCount s)).set .rcx (wrapperOutputCapacity s) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 28#64 := by
  simp only [wrapperReadCode, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live),
    move_effect _ .r12 .rdx (by exact live), move_effect _ .r13 .rcx (by exact live), move_effect _ .r14 .r8 (by exact live)]
  rw [immediate_effect _ .rax 1#64 rfl (by exact live)]
  rw [load_word_effect _ .r15 .r12 16#64 5 (by exact live)]
  rw [load_word_effect _ .rcx .r14 0#64 3 (by exact live)]
  simp (config := {decide := true}) [wrapperInputCount, wrapperOutputCapacity, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, live]

structure WrapperHeaderRead (s : Cpu) : Prop where
  count : ∀ j : Fin 8, 48 ≤ (s.regs.get .rdx + 16#64 + BitVec.ofNat 64 j.val - savedBase s).toNat
  capacity : ∀ j : Fin 8, 48 ≤ (s.regs.get .r8 + BitVec.ofNat 64 j.val - savedBase s).toNat

structure WrapperEntryResult (s out : Cpu) : Prop where
  status : out.regs.get .rax = 1#64
  key : out.regs.get .rbx = s.regs.get .rdi
  counter : out.regs.get .rbp = s.regs.get .rsi
  input : out.regs.get .r12 = s.regs.get .rdx
  associated : out.regs.get .r13 = s.regs.get .rcx
  target : out.regs.get .r14 = s.regs.get .r8
  count : out.regs.get .r15 = wrapperInputCount s
  stack : out.regs.get .rsp = wrapperStack s
  memory : out.mem = pushedMemory s 6
  live : out.ms = none

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem wrapper_entry_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (access : WrapperHeaderRead s) :
    WrapperEntryResult s (wrapperRead s) ∧ (wrapperRead s).regs.get .rcx = wrapperOutputCapacity s ∧
    (wrapperRead s).rip = wrapperPC base 0x2d := by
  let entered := wrapperEnter s
  let out := wrapperRead s
  have shape : entered = _ := caller_enter_execution s 824#64 7 live
  obtain ⟨status, cursor, regs, memory⟩ := entered_caller_state s 824#64 7
  have alive : entered.ms = none := (congrArg Cpu.ms shape).trans (status.trans live)
  have mem : entered.mem = pushedMemory s 6 := (congrArg Cpu.mem shape).trans memory
  have entryPC : entered.rip = s.rip + 17#64 := (congrArg Cpu.rip shape).trans cursor
  have entryRegs : entered.regs = s.regs.set .rsp (wrapperStack s) := (congrArg Cpu.regs shape).trans regs
  have inputCount : wrapperInputCount entered = wrapperInputCount s := by
    rw [wrapperInputCount, wrapperInputCount, entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx), mem]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    exact encrypt4_pushes_outside s _ (access.count ⟨j,hj⟩)
  have outputCap : wrapperOutputCapacity entered = wrapperOutputCapacity s := by
    rw [wrapperOutputCapacity, wrapperOutputCapacity, entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r8), mem]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    exact encrypt4_pushes_outside s _ (access.capacity ⟨j,hj⟩)
  obtain ⟨outRegs, image, running, atGuard⟩ := wrapper_read_code_effect entered alive
  have registers : out.regs = ((((((((s.regs.set .rsp (wrapperStack s)).set .rbx (s.regs.get .rdi)).set .rbp
      (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8)).set .rax 1#64).set
      .r15 (wrapperInputCount s)).set .rcx (wrapperOutputCapacity s) := by
    rw [show out.regs = _ from outRegs, inputCount, outputCap, entryRegs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have pos : out.rip = wrapperPC base 0x2d := by
    rw [show out.rip = _ from atGuard, entryPC, pc, wrapper_pc_plus, wrapper_pc_plus]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, image.trans mem, running⟩, ?_, pos⟩ <;>
    rw [registers] <;> simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]

theorem wrapper_guard_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (access : WrapperHeaderRead s) (exit : canonical (wrapperPC base 0x202) = true) :
    WrapperEntryResult s (wrapperGuard s) ∧ (wrapperGuard s).rip = wrapperPC base
      (if (wrapperOutputCapacity s).toNat < 40 + (wrapperInputCount s).toNat then 0x202 else 0x40) := by
  let atGuard := wrapperRead s
  let out := wrapperGuard s
  obtain ⟨entered, cap, cursor⟩ := wrapper_entry_effect base s live pc access
  have target : canonical (atGuard.rip + 0x1d5#64) = true := by
    rw [show atGuard.rip = _ from cursor, wrapper_pc_plus]
    exact exit
  obtain ⟨position, mem, running, keep, _⟩ := guard_effect atGuard entered.live target
  refine ⟨⟨(keep _ (by decide)).trans entered.status, (keep _ (by decide)).trans entered.key,
    (keep _ (by decide)).trans entered.counter, (keep _ (by decide)).trans entered.input, (keep _ (by decide)).trans entered.associated, (keep _ (by decide)).trans entered.target,
    (keep _ (by decide)).trans entered.count, (keep _ (by decide)).trans entered.stack, mem.trans entered.memory, running⟩, ?_⟩
  change out.rip = _
  rw [show out.rip = _ from position, show atGuard.regs.get .rcx = _ from cap, show atGuard.regs.get .r15 = _ from entered.count,
    show atGuard.rip = _ from cursor, wrapper_pc_plus, wrapper_pc_plus]
  split <;> rfl

end Crypto.AES128GCMAE.X86_64
