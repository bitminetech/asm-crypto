import Proofs.KzgChallenge.X86Setup
import Proofs.KzgComputeKzgProof.X86Control
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

open Crypto.Poly1305.X86_64 (step_add_operand)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000


open Crypto.Kzg.Challenge.X86_64 (lea_q store_reg_q)

def decodeReady (s : Cpu) : Cpu :=
  {s with regs := ((s.regs).set .rsi (s.regs.get .r13 + 131072#64)).set .rdi (s.regs.get .r12), rip := s.rip + 10#64}

theorem prepare_decode_effect (s : Cpu) (live : s.ms = none) :
    execute prepareDecode s = decodeReady s := by
  simp only [prepareDecode,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_q _ .rsi _ _ _ live,
    move_effect _ .rdi _ (by exact live)]
  simp (config := {decide := true}) [decodeReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

def openingReady (s : Cpu) : Cpu :=
  {s with regs := ((((((s.regs).set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .r13)).set .rdx (s.regs.get .r13 + 131072#64)).set .rcx (s.regs.get .r13 + 131280#64)).set .r8 (s.regs.get .r13 + 131136#64)).set .r9 (s.regs.get .r13 + 131104#64), rip := s.rip + 34#64}

theorem prepare_opening_effect (s : Cpu) (live : s.ms = none) :
    execute prepareOpening s = openingReady s := by
  simp only [prepareOpening,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi _ live,
    move_effect _ .rsi _ (by exact live),
    lea_q _ .rdx _ _ _ (by exact live),
    lea_q _ .rcx _ _ _ (by exact live),
    lea_q _ .r8 _ _ _ (by exact live),
    lea_q _ .r9 _ _ _ (by exact live)]
  simp (config := {decide := true}) [openingReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

def compressReady (s : Cpu) : Cpu :=
  {s with regs := ((s.regs).set .rdi (s.regs.get .r13 + 131136#64)).set .rsi (s.regs.get .r14), rip := s.rip + 10#64}

theorem prepare_compress_effect (s : Cpu) (live : s.ms = none) :
    execute prepareCompress s = compressReady s := by
  simp only [prepareCompress,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_q _ .rdi _ _ _ live,
    lea_q _ .rsi _ _ _ (by exact live)]
  simp (config := {decide := true}) [compressReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

def encodeReady (s : Cpu) : Cpu :=
  {s with regs := ((s.regs).set .rdi (s.regs.get .r13 + 131104#64)).set .rsi (s.regs.get .r15), rip := s.rip + 10#64}

theorem prepare_encode_effect (s : Cpu) (live : s.ms = none) :
    execute prepareEncode s = encodeReady s := by
  simp only [prepareEncode,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_q _ .rdi _ _ _ live,
    lea_q _ .rsi _ _ _ (by exact live)]
  simp (config := {decide := true}) [encodeReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl


end Crypto.Kzg.ComputeKzgProof.X86_64
