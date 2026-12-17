import Proofs.KzgComputeBlobKzgProof.X86Parser
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.Kzg.ComputeCells.X86_64 (call_effect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

theorem send_parse {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 84#64)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (parseBase base) = true)
    (r0 : u.regs.get .rbp = (buffers s n).input.base)
    (r1 : u.regs.get .r13 = (buffers s n).poly.base)
    (r2 : u.regs.get .r14 = (buffers s n).output.base)
    : let v := execute (prepareParse ++ [parseCall]) u
      ParseArgs base s v n ∧
      v.ms = none ∧ v.mem = u.mem.writeSize .q (localStack s) (base + 102#64) ∧
      v.regs.get .r14 = (buffers s n).output.base ∧
      v.regs.get .r13 = (buffers s n).poly.base ∧
      v.regs.get .r12 = u.regs.get .r12 ∧
    v.regs.get .rbp = u.regs.get .rbp ∧
    v.regs.get .rbx = u.regs.get .rbx := by
  dsimp only
  rw [execute_append,prepare_parse_effect base u pc live]
  have site : (parseReady base u).rip = base + BitVec.ofNat 64 x86ParseCall := by
    change u.rip + 13#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [execute,List.foldl_cons,List.foldl_nil,parseCall]
  rw [call_effect x86ParseDelta x86ParseCall base (parseReady base u) site live target]
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,live,localStack,BitVec.sub_sub,parseReady,pc,stack,r0,r1,r2,
    countAddress,BitVec.add_assoc]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,
    regionSlice,BitVec.add_assoc]
  all_goals rfl



end Crypto.Kzg.ComputeBlobKzgProof.X86_64
