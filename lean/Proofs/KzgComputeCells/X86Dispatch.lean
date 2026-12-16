import Proofs.KzgComputeCells.X86Parser
import Proofs.KzgComputeCells.X86CoeffInvoke
import Proofs.KzgComputeCells.X86ExtendInvoke
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

theorem send_parse {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 43#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (parseBase base) = true)
    (r0 : u.regs.get .rdi = (buffers s n).input.base)
    (r1 : u.regs.get .rbp = (buffers s n).scratch.base)
    (r2 : u.regs.get .r12 = (buffers s n).output.base)
    : let v := execute (prepareParse ++ [parseCall]) u
      ParseArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 62#64) ∧
      v.regs.get .r12 = (buffers s n).output.base ∧
      v.regs.get .r13 = (buffers s n).poly.base := by
  dsimp only
  rw [execute_append,prepare_parse_effect base u pc live]
  have site : (parseReady base u).rip = base + BitVec.ofNat 64 x86ParseCall := by
    change u.rip + 14#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,parseCall]
  rw [call_effect x86ParseDelta x86ParseCall base (parseReady base u) site live target]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,parseReady,pc,stack,r0,r1,r2,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.values,Buffers.forwardRoots,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_coeff {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 66#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (coeffBase base) = true)
    (r2 : u.regs.get .r12 = (buffers s n).output.base)
    (r3 : u.regs.get .r13 = (buffers s n).poly.base)
    : let v := execute (prepareCoeff ++ [coeffCall]) u
      CoeffArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 84#64) ∧
      v.regs.get .r12 = (buffers s n).output.base ∧
      v.regs.get .r13 = (buffers s n).poly.base ∧
      v.regs.get .r14 = (buffers s n).inverseRoots.base := by
  dsimp only
  rw [execute_append,prepare_coeff_effect u live]
  have site : (coeffReady u).rip = base + BitVec.ofNat 64 x86CoeffCall := by
    change u.rip + 13#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,coeffCall]
  rw [call_effect x86CoeffDelta x86CoeffCall base (coeffReady u) site (by simp only [coeffReady,live]) target]
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,coeffReady,pc,stack,r2,r3,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.values,Buffers.forwardRoots,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_extend {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 84#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (extendBase base) = true)
    (r2 : u.regs.get .r12 = (buffers s n).output.base)
    (r3 : u.regs.get .r13 = (buffers s n).poly.base)
    (r4 : u.regs.get .r14 = (buffers s n).inverseRoots.base)
    : let v := execute (prepareExtend ++ [extendCall]) u
      ExtendArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 105#64) := by
  dsimp only
  rw [execute_append,prepare_extend_effect u live]
  have site : (extendReady u).rip = base + BitVec.ofNat 64 x86ExtendCall := by
    change u.rip + 16#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,extendCall]
  rw [call_effect x86ExtendDelta x86ExtendCall base (extendReady u) site (by simp only [extendReady,live]) target]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,extendReady,pc,stack,r2,r3,r4,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.values,Buffers.forwardRoots,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeCells.X86_64
