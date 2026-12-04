import Proofs.BlsG1Neg.X86CopyLoop
import Proofs.BlsG1Neg.X86Frame

namespace Crypto.BlsG1Neg.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def startCopy (s : Cpu) (off : Val) (width : Nat) : Cpu :=
  {s with
    regs := (s.regs.set .rcx (s.regs.get .rbx + off)).set .rdx (s.regs.get .rbp + off)
    rip := s.rip + BitVec.ofNat 64 width + 4#64}

theorem copy_start_effect (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    execute [address .rcx .rbx off width, address .rdx .rbp off 4] s = startCopy s off width := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rcx .rbx off width live, address_effect _ .rdx .rbp off 4 (by exact live)]
  simp (config := {decide := true}) [startCopy, Regs.get_set_ne]

structure CoordinateCopied (s t : Cpu) (off : Val) (width : Nat) : Prop where
  memory : t.mem = copiedMemory 6 s.mem (s.regs.get .rbx + off) (s.regs.get .rbp + off)
  pc : t.rip = s.rip + BitVec.ofNat 64 width + 4#64 + 84#64
  live : t.ms = none
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem coordinate_copy (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    CoordinateCopied s (execute (copyCoordinate off width) s) off width := by
  let ready := startCopy s off width
  have step := copy_sequence 6 ready live
  have src : ready.regs.get .rcx = s.regs.get .rbx + off := by
    simp (config := {decide := true}) [ready, startCopy, Regs.get_set_ne, Regs.get_set_same]
  have dst : ready.regs.get .rdx = s.regs.get .rbp + off := by
    simp [ready, startCopy, Regs.get_set_same]
  rw [copyCoordinate, execute_append, copy_start_effect s off width live]
  refine ⟨?_, step.pc, step.live, ?_⟩
  · change (execute (copySequence 6) ready).mem = _
    exact step.memory.trans (congrArg₂ (copiedMemory 6 s.mem) src dst)
  · intro r a c d
    refine (step.kept r a c d).trans ?_
    exact (Regs.get_set_ne _ _ _ _ (Ne.symm d)).trans (Regs.get_set_ne _ _ _ _ (Ne.symm c))

def setArguments (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rdi (s.regs.get .rbp + 48#64)).set .rsi (s.regs.get .rbx + 48#64)
    rip := s.rip + 8#64}

theorem arguments_effect (s : Cpu) (live : s.ms = none) : execute arguments s = setArguments s := by
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rdi .rbp 48 4 live, address_effect _ .rsi .rbx 48 4 (by exact live)]
  simp (config := {decide := true}) [setArguments, Regs.get_set_ne, BitVec.add_assoc]

def firstCopy (s : Cpu) : Cpu := execute (copyCoordinate 0 3) (framed s)
def secondCopy (s : Cpu) : Cpu := execute (copyCoordinate 96 4) (firstCopy s)
def prepared (s : Cpu) : Cpu := setArguments (secondCopy s)

theorem prefix_effect (s : Cpu) (live : s.ms = none) : execute beforeCall s = prepared s := by
  have framedLive : (framed s).ms = none :=
    (Crypto.HMACSHA256.X86_64.entered_frame_live .key s).trans live
  have first := coordinate_copy (framed s) 0 3 framedLive
  have firstLive : (firstCopy s).ms = none := first.live
  have second := coordinate_copy (firstCopy s) 96 4 firstLive
  unfold beforeCall
  simp only [execute_append, frame_enter s live]
  change execute arguments (secondCopy s) = _
  exact arguments_effect _ second.live

end Crypto.BlsG1Neg.X86_64
