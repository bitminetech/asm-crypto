import Proofs.BlsG1Neg.X86Entry

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Neg.X86_64 (address address_effect copyCoordinate coordinate_copy)

def argsState (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rdi (s.regs.get .rsp + 0#64)).set .rsi (s.regs.get .rbp + 48#64)
    rip := s.rip + 8#64}

theorem arguments_effect (s : Cpu) (live : s.ms = none) : execute arguments s = argsState s := by
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [address_effect _ .rdi .rsp 0 4 live, address_effect _ .rsi .rbp 48 4 (by exact live)]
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
    (prepared s).regs.get .rdi = s.regs.get .rsp - 104#64 ∧
    (prepared s).regs.get .rsi = s.regs.get .rsi + 48#64 ∧
    (prepared s).regs.get .rsp = s.regs.get .rsp - 104#64 ∧
    (prepared s).rip = s.rip + 303#64 ∧ (prepared s).ms = none := by
  have active : (entered s).ms = none := (entry_public s).2.2.2.2.trans live
  have first := coordinate_copy (entered s) 0 3 active
  have second := coordinate_copy (firstCopy s) 96 4 first.live
  have third := staged_copy (secondCopy s) second.live
  have keep (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdx) :
      (staged s).regs.get r = (entered s).regs.get r :=
    (third.kept r a c d).trans ((second.kept r a c d).trans (first.kept r a c d))
  have sp := (keep .rsp (by decide) (by decide) (by decide)).trans (entry_public s).2.2.1
  have bp := (keep .rbp (by decide) (by decide) (by decide)).trans (entry_public s).2.1
  have alive : (staged s).ms = none := third.live
  have pc : (staged s).rip = s.rip + 295#64 := by
    have p3 : (staged s).rip = (secondCopy s).rip + 92#64 := third.pc
    have p2 : (secondCopy s).rip = (firstCopy s).rip + 4#64 + 4#64 + 84#64 := second.pc
    have p1 : (firstCopy s).rip = (entered s).rip + 3#64 + 4#64 + 84#64 := first.pc
    rw [p3, p2, p1, (entry_public s).2.2.2.1]
    simp [BitVec.add_assoc]
  simp (config := {decide := true}) [prepared, argsState, Regs.get_set_same, Regs.get_set_ne,
    sp, bp, pc, alive, BitVec.add_assoc]

#print axioms prefix_public
#print axioms prefix_effect
end Crypto.BlsG1Neg.X86Profiles
