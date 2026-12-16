import Proofs.KzgComputeChallenge.X86HashReturn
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

def encodeReady (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rdi (s.regs.get .r14 + 131216#64)).set .rsi (s.regs.get .r13)
    rip := s.rip + 11#64}

theorem prepare_encode_effect (s : Cpu) (live : s.ms = none) :
    execute prepareEncode s = encodeReady s := by
  simp only [prepareEncode,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ _ _ live rfl,step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [encodeReady,Regs.get_set_ne,Ea.addr,Ea.offset,Value.writeView_q,BitVec.add_assoc]
  all_goals rfl

open Crypto.HMACSHA256 (regionSlice)

structure EncodeArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = encodeBase base
  stack : u.regs.get .rsp = localStack s
  input : u.regs.get .rdi = (buffers s n).digest.base
  dest : u.regs.get .rsi = (buffers s n).output.base

theorem send_encode {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 128#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (encodeBase base) = true)
    (r1 : u.regs.get .r14 = (buffers s n).poly.base)
    (r2 : u.regs.get .r13 = (buffers s n).output.base)
    : let v := execute (prepareEncode ++ [encodeCall]) u
      EncodeArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 144#64) := by
  dsimp only
  rw [execute_append,prepare_encode_effect u live]
  have site : (encodeReady u).rip = base + BitVec.ofNat 64 x86EncodeCall := by
    change u.rip + 11#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,encodeCall]
  unfold encodeBase at target
  change canonical (inputAddress base x86EncodeDelta) = true at target
  have vl : (encodeReady u).ms = none := by simp only [encodeReady,live]
  rw [call_effect x86EncodeDelta x86EncodeCall base (encodeReady u) site vl target]
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,encodeReady,pc,stack,r1,r2,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.digest,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc]
  all_goals rfl


end Crypto.Kzg.ComputeChallenge.X86_64
