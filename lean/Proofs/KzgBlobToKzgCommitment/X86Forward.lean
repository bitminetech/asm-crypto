import Proofs.KzgBlobToKzgCommitment.X86Combination
import Proofs.KzgBlobToKzgCommitment.X86Arguments
import Proofs.KzgBlobToKzgCommitment.X86Dispatch

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

open Crypto.HMACSHA256 (regionSlice)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.ComputeCells.X86_64 (call_effect)

theorem send_lincomb {base : Val} {s u : Cpu} {n : Nat}
    (pc : u.rip = base + 80#64) (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (live : u.ms = none) (target : canonical (lincombBase base) = true)
    (points : u.regs.get .rbx = (buffers s n).settings)
    (poly : u.regs.get .r14 = (buffers s n).poly.base)
    (output : u.regs.get .r13 = (buffers s n).dest) :
    let v := execute (prepareLincomb ++ [lincombCall]) u
    LincombArgs base s v n ∧ v.regs.get .rsp = localStack s ∧ v.ms = none ∧
    v.mem = (headerMem u).writeSize .q (localStack s) (base + 147#64) ∧
    v.regs.get .r13 = (buffers s n).dest ∧ v.regs.get .r14 = (buffers s n).poly.base := by
  dsimp only
  rw [execute_append]
  obtain ⟨regs,mem,atCall,ok⟩ := prepare_lincomb_effect u live
  have site : (execute prepareLincomb u).rip = base + BitVec.ofNat 64 x86LincombCall := by
    rw [atCall,pc,BitVec.add_assoc]
    rfl
  change canonical (Crypto.Kzg.ComputeCells.X86_64.inputAddress base x86LincombDelta) = true at target
  simp only [execute,List.foldl_cons,List.foldl_nil] at site mem regs ok ⊢
  unfold lincombCall
  rw [call_effect x86LincombDelta x86LincombCall base _ site ok target]
  refine ⟨⟨rfl,?_⟩,?_⟩
  all_goals simp only [G1Lincomb.X86_64.request,regs,mem,site,ok]
  all_goals simp (config := {decide := true}) [readyRegs,allocated,Regs.get_set_ne,BitVec.add_assoc,
    localStack,BitVec.sub_sub,points,poly,output,stack]
  all_goals try simp only [buffers,Buffers.combination,Buffers.poly,Buffers.length,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.X86_64
