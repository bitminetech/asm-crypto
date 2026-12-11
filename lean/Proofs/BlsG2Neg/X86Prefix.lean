import Proofs.BlsG2Neg.X86Code
import Proofs.BlsG1Neg.X86CopyLoop
import Proofs.BlsG1Neg.X86Frame

namespace Crypto.BlsG2Neg.X86_64

open X86
open Crypto.BlsG1Neg.X86_64 (address_effect copy_sequence copiedMemory copySequence)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

open Crypto.HMACSHA256.X86_64 (enteredFrame enter_frame entered_frame_register entered_frame_pc entered_frame_live prologue_decoded)

def framed (s : Cpu) : Cpu :=
  let frame := enteredFrame .key s
  {frame with
    regs := (frame.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdi)
    rip := s.rip + 20#64}

private theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  unfold move Crypto.BlsG1Neg.X86_64.move
  rw [step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

theorem frame_enter (s : Cpu) (live : s.ms = none) : execute entry s = framed s := by
  rw [entry, execute_append]
  have saved : execute (Crypto.HMACSHA256.X86_64.saveCode .key) s = enteredFrame .key s := by
    have proof := enter_frame .key s live
    unfold Crypto.HMACSHA256.X86_64.runRange at proof
    rw [prologue_decoded .key] at proof
    change some (execute (Crypto.HMACSHA256.X86_64.saveCode .key) s) = some (enteredFrame .key s) at proof
    exact Option.some.inj proof
  rw [saved]
  have active := (entered_frame_live .key s).trans live
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rsi active, move_effect _ .rbp .rdi (by exact active)]
  simp (config := {decide := true}) [framed, entered_frame_register, entered_frame_pc,
    Regs.get_set_ne, BitVec.add_assoc]

def startCopy (s : Cpu) (off : Val) (sourceLength targetLength : Nat) : Cpu :=
  {s with
    regs := (s.regs.set .rcx (s.regs.get .rbp + off)).set .rdx (s.regs.get .rbx + off)
    rip := s.rip + BitVec.ofNat 64 sourceLength + BitVec.ofNat 64 targetLength}

theorem copy_start_effect (s : Cpu) (off : Val) (sourceLength targetLength : Nat) (live : s.ms = none) :
    execute [address .rcx .rbp off sourceLength, address .rdx .rbx off targetLength] s = startCopy s off sourceLength targetLength := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rcx .rbp off sourceLength live, address_effect _ .rdx .rbx off targetLength (by exact live)]
  simp (config := {decide := true}) [startCopy, Regs.get_set_ne]

structure CoordinateCopied (s t : Cpu) (off : Val) (sourceLength targetLength : Nat) : Prop where
  memory : t.mem = copiedMemory 12 s.mem (s.regs.get .rbp + off) (s.regs.get .rbx + off)
  pc : t.rip = s.rip + BitVec.ofNat 64 sourceLength + BitVec.ofNat 64 targetLength + 168#64
  live : t.ms = none
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem coordinate_copy (s : Cpu) (off : Val) (sourceLength targetLength : Nat) (live : s.ms = none) :
    CoordinateCopied s (execute (copyCoordinate off sourceLength targetLength) s) off sourceLength targetLength := by
  let ready := startCopy s off sourceLength targetLength
  have step := copy_sequence 12 ready live
  have src : ready.regs.get .rcx = s.regs.get .rbp + off := by
    simp (config := {decide := true}) [ready, startCopy, Regs.get_set_ne, Regs.get_set_same]
  have dst : ready.regs.get .rdx = s.regs.get .rbx + off := by
    simp [ready, startCopy, Regs.get_set_same]
  rw [copyCoordinate, execute_append, copy_start_effect s off sourceLength targetLength live]
  refine ⟨?_, step.pc, step.live, ?_⟩
  · change (execute (copySequence 12) ready).mem = _
    exact step.memory.trans (congrArg₂ (copiedMemory 12 s.mem) src dst)
  · intro r a c d
    refine (step.kept r a c d).trans ?_
    exact (Regs.get_set_ne _ _ _ _ (Ne.symm d)).trans (Regs.get_set_ne _ _ _ _ (Ne.symm c))

def setArguments (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rdi (s.regs.get .rbp + 96#64)).set .rsi (s.regs.get .rbx + 96#64)
    rip := s.rip + 8#64}

theorem arguments_effect (s : Cpu) (live : s.ms = none) : execute arguments s = setArguments s := by
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rdi .rbp 96 4 live, address_effect _ .rsi .rbx 96 4 (by exact live)]
  simp (config := {decide := true}) [setArguments, Regs.get_set_ne, BitVec.add_assoc]

def firstCopy (s : Cpu) : Cpu := execute (copyCoordinate 0 4 3) (framed s)
def secondCopy (s : Cpu) : Cpu := execute (copyCoordinate 192 7 7) (firstCopy s)
def prepared (s : Cpu) : Cpu := setArguments (secondCopy s)

theorem prefix_effect (s : Cpu) (live : s.ms = none) : execute beforeCall s = prepared s := by
  have framedLive : (framed s).ms = none :=
    (Crypto.HMACSHA256.X86_64.entered_frame_live .key s).trans live
  have first := coordinate_copy (framed s) 0 4 3 framedLive
  have firstLive : (firstCopy s).ms = none := first.live
  have second := coordinate_copy (firstCopy s) 192 7 7 firstLive
  unfold beforeCall
  have init : execute entry s = framed s := frame_enter s live
  simp only [execute_append, init]
  change execute arguments (secondCopy s) = _
  exact arguments_effect _ second.live

end Crypto.BlsG2Neg.X86_64
