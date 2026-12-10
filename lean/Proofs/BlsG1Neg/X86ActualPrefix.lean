import Proofs.BlsG1Neg.X86Entry

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Neg.X86_64 (address address_effect copy_sequence copySequence)

def startCopy (s : Cpu) (off : Val) (width : Nat) : Cpu :=
  {s with
    regs := (s.regs.set .rcx (s.regs.get .rdi + off)).set .rdx (s.regs.get .rsi + off)
    rip := s.rip + BitVec.ofNat 64 width + BitVec.ofNat 64 width}

theorem copy_start_effect (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    execute [address .rcx .rdi off width, address .rdx .rsi off width] s = startCopy s off width := by
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rcx .rdi off width live, address_effect _ .rdx .rsi off width (by exact live)]
  simp (config := {decide := true}) [startCopy, Regs.get_set_ne]

structure CoordinateCopied (s t : Cpu) (off : Val) (width : Nat) : Prop where
  memory : t.mem = Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem (s.regs.get .rdi + off) (s.regs.get .rsi + off)
  pc : t.rip = s.rip + BitVec.ofNat 64 width + BitVec.ofNat 64 width + 84#64
  live : t.ms = none
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem coordinate_copy (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    CoordinateCopied s (execute (copyCoordinate off width) s) off width := by
  let ready := startCopy s off width
  have step := copy_sequence 6 ready live
  have src : ready.regs.get .rcx = s.regs.get .rdi + off := by
    simp (config := {decide := true}) [ready, startCopy, Regs.get_set_ne, Regs.get_set_same]
  have dst : ready.regs.get .rdx = s.regs.get .rsi + off := by
    simp [ready, startCopy, Regs.get_set_same]
  rw [copyCoordinate, execute_append, copy_start_effect s off width live]
  refine ⟨?_, step.pc, step.live, ?_⟩
  · change (execute (copySequence 6) ready).mem = _
    exact step.memory.trans (congrArg₂ (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem) src dst)
  · intro r a c d
    refine (step.kept r a c d).trans ?_
    exact (Regs.get_set_ne _ _ _ _ (Ne.symm d)).trans (Regs.get_set_ne _ _ _ _ (Ne.symm c))

def argsState (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rdi (s.regs.get .rsp + 0#64)).set .rsi (s.regs.get .rsi + 48#64)
    rip := s.rip + 8#64}

theorem arguments_effect (s : Cpu) (live : s.ms = none) : execute arguments s = argsState s := by
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rdi .rsp 0 4 live, address_effect _ .rsi .rsi 48 4 (by exact live)]
  simp (config := {decide := true}) [argsState, Regs.get_set_ne, BitVec.add_assoc]

def firstCopy (s : Cpu) := execute (copyCoordinate 0 3) (entered s)
def secondCopy (s : Cpu) := execute (copyCoordinate 96 4) (firstCopy s)
def staged (s : Cpu) := execute stagedCopy (secondCopy s)
def prepared (s : Cpu) := argsState (staged s)

theorem prefix_effect (s : Cpu) (live : s.ms = none) : execute beforeCall s = prepared s := by
  have active : (entered s).ms = none := (entry_public s).2.2.2.2.trans live
  have first := coordinate_copy (entered s) 0 3 active
  have second := coordinate_copy (firstCopy s) 96 4 first.live
  have third := staged_copy (secondCopy s) second.live
  unfold beforeCall
  simp only [execute_append, entry_effect s live]
  change execute arguments (staged s) = _
  exact arguments_effect _ third.live

theorem prefix_public (s : Cpu) (live : s.ms = none) :
    (prepared s).regs.get .rdi = s.regs.get .rsp - 56#64 ∧
    (prepared s).regs.get .rsi = s.regs.get .rsi + 48#64 ∧
    (prepared s).regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    (prepared s).rip = s.rip + 286#64 ∧ (prepared s).ms = none := by
  have active : (entered s).ms = none := (entry_public s).2.2.2.2.trans live
  have first := coordinate_copy (entered s) 0 3 active
  have second := coordinate_copy (firstCopy s) 96 4 first.live
  have third := staged_copy (secondCopy s) second.live
  have keep (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdx) :
      (staged s).regs.get r = (entered s).regs.get r :=
    (third.kept r a c d).trans ((second.kept r a c d).trans (first.kept r a c d))
  have sp := (keep .rsp (by decide) (by decide) (by decide)).trans (entry_public s).2.2.1
  have bp := (keep .rsi (by decide) (by decide) (by decide)).trans (entry_public s).2.1
  have alive : (staged s).ms = none := third.live
  have pc : (staged s).rip = s.rip + 278#64 := by
    have p3 : (staged s).rip = (secondCopy s).rip + 92#64 := third.pc
    have p2 : (secondCopy s).rip = (firstCopy s).rip + 4#64 + 4#64 + 84#64 := second.pc
    have p1 : (firstCopy s).rip = (entered s).rip + 3#64 + 3#64 + 84#64 := first.pc
    rw [p3, p2, p1, (entry_public s).2.2.2.1]
    simp [BitVec.add_assoc]
  simp (config := {decide := true}) [prepared, argsState, Regs.get_set_same, Regs.get_set_ne,
    sp, bp, pc, alive, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prefix_memory (s : Cpu) (live : s.ms = none) :
    (prepared s).mem = Crypto.BlsG1Neg.X86_64.copiedMemory 6
      (Crypto.BlsG1Neg.X86_64.copiedMemory 6
        (Crypto.BlsG1Neg.X86_64.copiedMemory 6 (pushed s).mem
          (s.regs.get .rdi + 0#64) (s.regs.get .rsi + 0#64))
        (s.regs.get .rdi + 96#64) (s.regs.get .rsi + 96#64))
      (s.regs.get .rdi + 48#64) (s.regs.get .rsp - 56#64) := by
  have pub := entry_public s
  have active : (entered s).ms = none := pub.2.2.2.2.trans live
  have first := coordinate_copy (entered s) 0 3 active
  have second := coordinate_copy (firstCopy s) 96 4 first.live
  have third := staged_copy (secondCopy s) second.live
  have keep (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdx) :
      (secondCopy s).regs.get r = (entered s).regs.get r :=
    (second.kept r a c d).trans (first.kept r a c d)
  have src := (keep .rdi (by decide) (by decide) (by decide)).trans pub.1
  have sp := (keep .rsp (by decide) (by decide) (by decide)).trans pub.2.2.1
  have src1 : (firstCopy s).regs.get .rdi = s.regs.get .rdi := (first.kept .rdi (by decide) (by decide) (by decide)).trans pub.1
  have dst1 : (firstCopy s).regs.get .rsi = s.regs.get .rsi := (first.kept .rsi (by decide) (by decide) (by decide)).trans pub.2.1
  have mem1 : (firstCopy s).mem = Crypto.BlsG1Neg.X86_64.copiedMemory 6 (pushed s).mem
      (s.regs.get .rdi + 0#64) (s.regs.get .rsi + 0#64) := by
    rw [show (firstCopy s).mem = _ from first.memory, pub.1, pub.2.1]
    rfl
  have mem2 : (secondCopy s).mem = Crypto.BlsG1Neg.X86_64.copiedMemory 6 (firstCopy s).mem
      (s.regs.get .rdi + 96#64) (s.regs.get .rsi + 96#64) := by
    rw [show (secondCopy s).mem = _ from second.memory, src1, dst1]
    rfl
  have mem3 : (staged s).mem = Crypto.BlsG1Neg.X86_64.copiedMemory 6 (secondCopy s).mem
      (s.regs.get .rdi + 48#64) (s.regs.get .rsp - 56#64) := by
    have h := third.memory
    rw [src, sp] at h
    exact h
  change (staged s).mem = _
  exact mem3.trans (congrArg (fun m => Crypto.BlsG1Neg.X86_64.copiedMemory 6 m
    (s.regs.get .rdi + 48#64) (s.regs.get .rsp - 56#64))
    (mem2.trans (congrArg (fun m => Crypto.BlsG1Neg.X86_64.copiedMemory 6 m
      (s.regs.get .rdi + 96#64) (s.regs.get .rsi + 96#64)) mem1)))

#print axioms prefix_memory
#print axioms prefix_public
#print axioms prefix_effect
end Crypto.BlsG1Neg.X86Profiles
