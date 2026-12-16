import Proofs.KzgChallenge.X86Setup
import Proofs.KzgComputeChallenge.X86ValidateNext
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

open Crypto.Kzg.Challenge.X86_64 (lea_q store_imm_q)

def hashReady (s : Cpu) : Cpu :=
  {s with
    regs := (((s.regs.set .rcx (s.regs.get .r14 + 131216#64)).set .rdi
      (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set .rdx (s.regs.get .r14 + 131248#64)
    mem := s.mem.writeSize .q (s.regs.get .r14 + 131248#64) 131240#64
    rip := s.rip + 27#64}

theorem prepare_hash_effect (s : Cpu) (live : s.ms = none) :
    execute prepareHash s = hashReady s := by
  simp only [prepareHash,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_q _ _ _ _ _ live,move_effect _ .rdi .rbx (by exact live),
    move_effect _ .rsi .rbp (by exact live),lea_q _ _ _ _ _ (by exact live),
    store_imm_q _ .rdx 0 131240 7 (by exact live)]
  simp (config := {decide := true}) [hashReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

open Crypto.HMACSHA256 (regionSlice)

structure HashArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = hashBase base
  stack : u.regs.get .rsp = localStack s
  input : u.regs.get .rdi = (buffers s n).input.base
  key : u.regs.get .rsi = (buffers s n).commit.base
  work : u.regs.get .rdx = (buffers s n).transcript.base
  digest : u.regs.get .rcx = (buffers s n).digest.base

theorem send_hash {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 96#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (hashBase base) = true)
    (r0 : u.regs.get .rbx = (buffers s n).input.base)
    (comm : u.regs.get .rbp = (buffers s n).commit.base)
    (r1 : u.regs.get .r14 = (buffers s n).poly.base)
    (r2 : u.regs.get .r13 = (buffers s n).output.base)
    : let v := execute (prepareHash ++ [hashCall]) u
      HashArgs base s v n ∧
      v.ms = none ∧ v.mem = (u.mem.writeSize .q (buffers s n).transcript.base 131240#64).writeSize .q (localStack s) (base + 128#64) ∧
      v.regs.get .rbx = (buffers s n).input.base ∧
      v.regs.get .rbp = (buffers s n).commit.base ∧
      v.regs.get .r13 = (buffers s n).output.base ∧
      v.regs.get .r14 = (buffers s n).poly.base := by
  dsimp only
  rw [execute_append,prepare_hash_effect u live]
  have site : (hashReady u).rip = base + BitVec.ofNat 64 x86HashCall := by
    change u.rip + 27#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,hashCall]
  unfold hashBase at target
  change canonical (inputAddress base x86HashDelta) = true at target
  have vl : (hashReady u).ms = none := by simp only [hashReady,live]
  rw [call_effect x86HashDelta x86HashCall base (hashReady u) site vl target]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,hashReady,pc,stack,r0,comm,r1,r2,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.commit,Buffers.digest,Buffers.transcript,Buffers.point,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc]
  all_goals rfl


end Crypto.Kzg.ComputeChallenge.X86_64
