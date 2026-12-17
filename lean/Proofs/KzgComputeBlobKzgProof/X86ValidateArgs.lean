import Proofs.KzgComputeBlobKzgProof.X86Pair
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open Crypto.Kzg.ComputeCells.X86_64 (call_effect)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

def validateReady (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .r13 (s.regs.get .r13 + 8#64)).set .rdi (s.regs.get .r12)).set .rsi (s.regs.get .r13 + 131144#64)
    flags := Flags.add .q (s.regs.get .r13) 8 s.flags
    rip := s.rip + 14#64}

theorem prepare_validate_effect (s : Cpu) (live : s.ms = none) :
    execute prepareValidate s = validateReady s := by
  simp only [prepareValidate,execute,List.foldl_cons,List.foldl_nil]
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl,move_effect _ .rdi .r12 (by exact live),step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Regs.get_set_same,validateReady,Poly1305.addWord,Cpu.readOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Regs.get_set_ne,Ea.addr,Ea.offset,Value.writeView_q,BitVec.add_assoc]

  rw [show BitVec.ofNat 64 ((s.regs.get .r13).toNat + 8) = s.regs.get .r13 + 8#64 from rfl,BitVec.add_assoc]
  rfl

open Crypto.HMACSHA256 (regionSlice)

structure ValidateArgs (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = validateBase base
  stack : u.regs.get .rsp = localStack s
  input : u.regs.get .rdi = (buffers s n).encoded.base
  point : u.regs.get .rsi = (buffers s n).point.base

theorem send_validate {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 56#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (validateBase base) = true)
    (r0 : u.regs.get .rbp = (buffers s n).input.base)
    (comm : u.regs.get .r12 = (buffers s n).encoded.base)
    (r1 : u.regs.get .r13 = (buffers s n).scratch.base)
    (r2 : u.regs.get .r14 = (buffers s n).output.base)
    : let v := execute (prepareValidate ++ [validateCall]) u
      ValidateArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 75#64) ∧
      v.regs.get .rbp = (buffers s n).input.base ∧
      v.regs.get .r12 = (buffers s n).encoded.base ∧
      v.regs.get .r14 = (buffers s n).output.base ∧
      v.regs.get .r13 = (buffers s n).poly.base ∧
    v.regs.get .rbx = u.regs.get .rbx := by
  dsimp only
  rw [execute_append,prepare_validate_effect u live]
  have site : (validateReady u).rip = base + BitVec.ofNat 64 x86ValidateCall := by
    change u.rip + 14#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,validateCall]
  unfold validateBase at target
  change canonical (inputAddress base x86ValidateDelta) = true at target
  have vl : (validateReady u).ms = none := by simp only [validateReady,live]
  rw [call_effect x86ValidateDelta x86ValidateCall base (validateReady u) site vl target]
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,validateReady,pc,stack,r0,comm,r1,r2,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.point,Buffers.scalar,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc,true_and]
  all_goals rfl


end Crypto.Kzg.ComputeBlobKzgProof.X86_64
