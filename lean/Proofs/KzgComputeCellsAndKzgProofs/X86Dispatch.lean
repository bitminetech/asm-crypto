import Proofs.KzgComputeCellsAndKzgProofs.X86Parser
import Proofs.KzgComputeCellsAndKzgProofs.X86CoeffInvoke
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

structure Fk20Args (base : Val) (s u : Cpu) (n : Nat) : Prop where
  pc : u.rip = fk20Base base
  stack : u.regs.get .rsp = localStack s
  setup : u.regs.get .rdi = (buffers s n).setup.base
  poly : u.regs.get .rsi = (buffers s n).poly.base
  arena : u.regs.get .rdx = (buffers s n).arena.base
  output : u.regs.get .rcx = (buffers s n).output.base
  out : u.regs.get .r8 = (buffers s n).out.base

theorem send_parse {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 52#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (parseBase base) = true)
    (r0 : u.regs.get .rbx = (buffers s n).setup.base)
    (r1 : u.regs.get .rbp = (buffers s n).input.base)
    (r2 : u.regs.get .r12 = (buffers s n).scratch.base)
    (r3 : u.regs.get .r13 = (buffers s n).output.base)
    (r4 : u.regs.get .r14 = (buffers s n).out.base)
    : let v := execute (prepareParse ++ [parseCall]) u
      ParseArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 75#64) ∧
      v.regs.get .rbx = (buffers s n).setup.base ∧
      v.regs.get .r13 = (buffers s n).output.base ∧
      v.regs.get .r14 = (buffers s n).out.base ∧
      v.regs.get .r15 = (buffers s n).poly.base := by
  dsimp only
  rw [execute_append,prepare_parse_effect base u pc live]
  have site : (parseReady base u).rip = base + BitVec.ofNat 64 x86ParseCall := by
    change u.rip + 18#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,parseCall]
  rw [call_effect x86ParseDelta x86ParseCall base (parseReady base u) site live target]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,parseReady,pc,stack,r0,r1,r2,r3,r4,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.arena,Buffers.setup,Buffers.out,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_coeff {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 79#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (coeffBase base) = true)
    (r0 : u.regs.get .rbx = (buffers s n).setup.base)
    (r3 : u.regs.get .r13 = (buffers s n).output.base)
    (r4 : u.regs.get .r14 = (buffers s n).out.base)
    (r5 : u.regs.get .r15 = (buffers s n).poly.base)
    : let v := execute (prepareCoeff ++ [coeffCall]) u
      CoeffArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 94#64) ∧
      v.regs.get .rbx = (buffers s n).setup.base ∧
      v.regs.get .r13 = (buffers s n).output.base ∧
      v.regs.get .r14 = (buffers s n).out.base ∧
      v.regs.get .r15 = (buffers s n).poly.base := by
  dsimp only
  rw [execute_append,prepare_coeff_effect u live]
  have site : (coeffReady u).rip = base + BitVec.ofNat 64 x86CoeffCall := by
    change u.rip + 10#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,coeffCall]
  rw [call_effect x86CoeffDelta x86CoeffCall base (coeffReady u) site (by simp only [coeffReady,live]) target]
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,coeffReady,pc,stack,r0,r3,r4,r5,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.arena,Buffers.setup,Buffers.out,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_fk20 {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 94#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (fk20Base base) = true)
    (r0 : u.regs.get .rbx = (buffers s n).setup.base)
    (r3 : u.regs.get .r13 = (buffers s n).output.base)
    (r4 : u.regs.get .r14 = (buffers s n).out.base)
    (r5 : u.regs.get .r15 = (buffers s n).poly.base)
    : let v := execute (prepareFk20 ++ [fk20Call]) u
      Fk20Args base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 118#64) := by
  dsimp only
  rw [execute_append,prepare_fk20_effect u live]
  have site : (fk20Ready u).rip = base + BitVec.ofNat 64 x86Fk20Call := by
    change u.rip + 19#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,fk20Call]
  rw [call_effect x86Fk20Delta x86Fk20Call base (fk20Ready u) site (by simp only [fk20Ready,live]) target]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,fk20Ready,pc,stack,r0,r3,r4,r5,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.arena,Buffers.setup,Buffers.out,regionSlice,BitVec.add_assoc]
  all_goals rfl


end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
