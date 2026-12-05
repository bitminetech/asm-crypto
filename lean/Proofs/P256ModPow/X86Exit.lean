import Proofs.P256ModPow.X86Entry

namespace Crypto.P256.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix)
open Crypto.X25519.Mul.X86_64 (writes)
open Crypto.P256.ModMul.X86_64 (restore restore_effect)

def outputCopy : List Instr := copyPrefix .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4

def outputMemory (s : Cpu) : Mem := writes s.mem (s.regs.get .rbx)
  (fun i => s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i))) 4

def popLocal : List Instr := [stackChange .add]

def OutputSeparation (s : Cpu) : Prop := ∀ i < 4, ∀ j : Fin 8,
  32 ≤ ((s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - (s.regs.get .rbx)).toNat

theorem exit_shape : leave = (outputCopy ++ popLocal) ++ restore := rfl

set_option maxHeartbeats 3500000 in
theorem add_stack (s : Cpu) (live : s.ms = none) :
    execute popLocal s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 72#64),
      flags := Flags.add .q (s.regs.get .rsp) 72#64 s.flags, rip := s.rip + 4#64} := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 72#64), 4⟩ s = _
  exact Crypto.HMACSHA256.X86_64.release_step s 72#64 4 live

structure Returned (s out : Cpu) : Prop where
  memory : out.mem = outputMemory s
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 128#64
  link : out.rip = (outputMemory s).readSize .q (s.regs.get .rsp + 120#64)
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
    (outputMemory s).readSize .q (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leave_effect (s : Cpu) (live : s.ms = none) (apart : OutputSeparation s)
    (canonicalTarget : canonical ((outputMemory s).readSize .q (s.regs.get .rsp + 120#64)) = true) :
    Returned s (execute leave s) := by
  let copied := execute outputCopy s
  have done := copy_prefix s .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 live
    (by decide) (by decide) (by simpa only [OutputSeparation, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using apart)
  have output : copied.mem = outputMemory s := by simpa [outputCopy, outputMemory] using done.memory
  have frame : copied.regs.get .rsp = s.regs.get .rsp := done.regs .rsp (by decide)
  let ready := execute popLocal copied
  have advanced := add_stack copied done.live
  have readyStack : ready.regs.get .rsp = s.regs.get .rsp + 72#64 := by
    change (execute popLocal copied).regs.get .rsp = _
    rw [advanced, Regs.get_set_same, frame]
  have readyMem : ready.mem = outputMemory s := by
    change (execute popLocal copied).mem = _
    rw [advanced]
    exact output
  have readyLive : ready.ms = none := (congrArg Cpu.ms advanced).trans done.live
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 48#64)) = true := by
    rw [readyMem, readyStack, BitVec.add_assoc]
    exact canonicalTarget
  have restored := restore_effect ready readyLive target
  rw [exit_shape, execute_append, execute_append]
  change Returned s (execute restore ready)
  refine ⟨restored.memory.trans readyMem, restored.live, ?_, ?_, ?_⟩
  · rw [restored.stack, readyStack, BitVec.add_assoc]
    rfl
  · rw [restored.link, readyMem, readyStack, BitVec.add_assoc]
    rfl
  · intro i
    rw [restored.registers i, readyMem, readyStack]

end Crypto.P256.ModPow.X86_64
