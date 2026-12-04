import Proofs.BlsFp6Add.X86Entry
import Proofs.BlsFp6Add.X86Coefficient

namespace Crypto.BlsFp6Add.X86_64

open X86
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)

local notation "F2" => Crypto.BlsFp2Add.X86_64.fullRun

def firstReady (s : Cpu) : Cpu := execute enter s
def firstEntry (s : Cpu) : Cpu := called s.rip 0 (firstReady s)
def firstReturned (s : Cpu) : Cpu := F2 (firstEntry s)
def secondReady (s : Cpu) : Cpu := execute (args 1) (firstReturned s)
def secondEntry (s : Cpu) : Cpu := called s.rip 1 (secondReady s)
def secondReturned (s : Cpu) : Cpu := F2 (secondEntry s)
def thirdReady (s : Cpu) : Cpu := execute (args 2) (secondReturned s)
def thirdEntry (s : Cpu) : Cpu := called s.rip 2 (thirdReady s)
def thirdReturned (s : Cpu) : Cpu := F2 (thirdEntry s)
def fullRun (s : Cpu) : Cpu := execute (returnCode 8#64 4) (thirdReturned s)

theorem first_setup (s : Cpu) (live : s.ms = none) :
    Crypto.BlsFp2Add.X86_64.Entered s (firstReady s) :=
  Crypto.BlsFp2Add.X86_64.lower_setup s live

structure Ready (start curr : Cpu) (lane : Fin 3) : Prop where
  live : curr.ms = none
  pc : curr.rip = start.rip + BitVec.ofNat 64 (callOffset lane)
  stack : curr.regs.get .rsp = start.regs.get .rsp - 56#64
  output : curr.regs.get .rdi = start.regs.get .rdi + argOffset lane
  left : curr.regs.get .rsi = start.regs.get .rsi + argOffset lane
  right : curr.regs.get .rdx = start.regs.get .rdx + argOffset lane
  savedDst : curr.regs.get .rbx = start.regs.get .rdi
  savedLeft : curr.regs.get .rbp = start.regs.get .rsi
  savedRight : curr.regs.get .r12 = start.regs.get .rdx

theorem first_ready (s : Cpu) (live : s.ms = none) : Ready s (firstReady s) 0 := by
  obtain ⟨running, pc, _, stack, result, left, right, savedDst, savedLeft, savedRight⟩ :=
    first_setup s live
  refine ⟨running, pc, stack, ?_, ?_, ?_, savedDst, savedLeft, savedRight⟩
  · simpa only [show argOffset 0 = 0#64 from rfl, BitVec.add_zero] using result
  · simpa only [show argOffset 0 = 0#64 from rfl, BitVec.add_zero] using left
  · simpa only [show argOffset 0 = 0#64 from rfl, BitVec.add_zero] using right

structure Returned (start out : Cpu) (lane : Fin 3) : Prop where
  live : out.ms = none
  pc : out.rip = resume start.rip lane
  stack : out.regs.get .rsp = start.regs.get .rsp - 56#64
  savedDst : out.regs.get .rbx = start.regs.get .rdi
  savedLeft : out.regs.get .rbp = start.regs.get .rsi
  savedRight : out.regs.get .r12 = start.regs.get .rdx

theorem call_result (start curr : Cpu) (lane : Fin 3) (ready : Ready start curr lane)
    (boundary : Crypto.BlsFp2Add.X86_64.Boundary (called start.rip lane curr)) :
    Returned start (F2 (called start.rip lane curr)) lane := by
  let entry := called start.rip lane curr
  have outcome := coefficient_effect entry boundary
  refine ⟨outcome.live, outcome.pc.trans (called_read_return start.rip lane curr), ?_, ?_, ?_, ?_⟩
  · have pushed : entry.regs.get .rsp = curr.regs.get .rsp - 8#64 := by simp only [entry, called, Regs.get_set_same]
    rw [outcome.stack, pushed, ready.stack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · exact (outcome.saved 0).trans ((called_reg start.rip lane curr .rbx (by decide)).trans ready.savedDst)
  · exact (outcome.saved 1).trans ((called_reg start.rip lane curr .rbp (by decide)).trans ready.savedLeft)
  · exact (outcome.saved 2).trans ((called_reg start.rip lane curr .r12 (by decide)).trans ready.savedRight)

theorem next_ready (start curr : Cpu) (previous next : Fin 3)
    (prior : Returned start curr previous)
    (site : resume start.rip previous + argLength next = start.rip + BitVec.ofNat 64 (callOffset next)) :
    Ready start (execute (args next) curr) next := by
  rw [args_effect next curr prior.live]
  refine ⟨prior.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change curr.rip + argLength next = _
    rw [prior.pc]
    exact site
  · simp [withArguments, Regs.get_set_ne, prior.stack]
  · simp [withArguments, Regs.get_set_ne, prior.savedDst]
  · simp [withArguments, Regs.get_set_ne, prior.savedLeft]
  · simp [withArguments, prior.savedRight]
  · simp [withArguments, Regs.get_set_ne, prior.savedDst]
  · simp [withArguments, Regs.get_set_ne, prior.savedLeft]
  · simp [withArguments, Regs.get_set_ne, prior.savedRight]

end Crypto.BlsFp6Add.X86_64
