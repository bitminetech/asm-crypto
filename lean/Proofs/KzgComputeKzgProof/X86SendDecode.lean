import Proofs.KzgComputeKzgProof.X86CallPaths
import Proofs.KzgComputeKzgProof.X86DecodeImage
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.X86_64

open Crypto.HMACSHA256 (regionSlice)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.ComputeCells.X86_64 (call_effect)

theorem send_decode {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 85#64) (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (decodeBase base) = true)
    (setup : u.regs.get .rbx = (buffers s n).settings)
    (dest : u.regs.get .r14 = (buffers s n).dest)
    (poly : u.regs.get .r13 = (buffers s n).poly.base)
    (z : u.regs.get .r12 = (buffers s n).z)
    (y : u.regs.get .r15 = (buffers s n).y) :
    let v := execute (prepareDecode ++ [decodeCall]) u
    DecodeArgs base s v n ∧ v.regs.get .rsp = localStack s ∧ v.ms = none ∧
    v.mem = u.mem.writeSize .q (localStack s) (base + 100#64) ∧
    v.regs.get .rbx = (buffers s n).settings ∧
    v.regs.get .r14 = (buffers s n).dest ∧
    v.regs.get .r13 = (buffers s n).poly.base ∧
    v.regs.get .r15 = (buffers s n).y := by
  dsimp only
  rw [execute_append,prepare_decode_effect u live]
  have site : (decodeReady u).rip = base + BitVec.ofNat 64 x86DecodeCall := by
    change u.rip + 10#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  change canonical (Crypto.Kzg.ComputeCells.X86_64.inputAddress base x86DecodeDelta) = true at target
  simp only [execute,List.foldl_cons,List.foldl_nil]
  unfold decodeCall
  rw [call_effect x86DecodeDelta x86DecodeCall base (decodeReady u) site (by simp only [decodeReady,live]) target]
  refine ⟨⟨rfl,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [decodeReady,pc,live,Regs.get_set_ne,BitVec.add_assoc,
    localStack,BitVec.sub_sub,setup,dest,poly,z,y,stack]
  all_goals try simp only [buffers,Buffers.encoded,Buffers.poly,Buffers.scalar,Buffers.answer,Buffers.value,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.X86_64
