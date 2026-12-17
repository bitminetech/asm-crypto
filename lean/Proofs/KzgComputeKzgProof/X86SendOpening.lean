import Proofs.KzgComputeKzgProof.X86CallPaths
import Proofs.KzgComputeKzgProof.X86OpeningMap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.X86_64

open Crypto.HMACSHA256 (regionSlice)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.ComputeCells.X86_64 (call_effect)

theorem send_opening {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 105#64) (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (openingBase base) = true)
    (setup : u.regs.get .rbx = (buffers s n).settings)
    (dest : u.regs.get .r14 = (buffers s n).dest)
    (poly : u.regs.get .r13 = (buffers s n).poly.base)
    (y : u.regs.get .r15 = (buffers s n).y) :
    let v := execute (prepareOpening ++ [openingCall]) u
    OpeningArgs base s v n ∧ v.regs.get .rsp = localStack s ∧ v.ms = none ∧
    v.mem = u.mem.writeSize .q (localStack s) (base + 144#64) ∧
    v.regs.get .r14 = (buffers s n).dest ∧
    v.regs.get .r15 = (buffers s n).y ∧
    v.regs.get .r13 = (buffers s n).poly.base := by
  dsimp only
  rw [execute_append,prepare_opening_effect u live]
  have site : (openingReady u).rip = base + BitVec.ofNat 64 x86OpeningCall := by
    change u.rip + 34#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  change canonical (Crypto.Kzg.ComputeCells.X86_64.inputAddress base x86OpeningDelta) = true at target
  simp only [execute,List.foldl_cons,List.foldl_nil]
  unfold openingCall
  rw [call_effect x86OpeningDelta x86OpeningCall base (openingReady u) site (by simp only [openingReady,live]) target]
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [openingReady,pc,live,Regs.get_set_ne,BitVec.add_assoc,
    localStack,BitVec.sub_sub,setup,dest,poly,y,stack]
  all_goals try simp only [buffers,Buffers.encoded,Buffers.poly,Buffers.scalar,Buffers.answer,Buffers.value,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.X86_64
