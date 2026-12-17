import Proofs.KzgBlobToKzgCommitment.ARMCombination
import Proofs.KzgBlobToKzgCommitment.ARMArguments
import Proofs.KzgBlobToKzgCommitment.ARMDispatch

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

open Crypto.HMACSHA256 (regionSlice)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)

theorem send_lincomb {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 88#64) (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (points : u.readReg64 .x19 = (buffers s n).settings)
    (poly : u.readReg64 .x23 = (buffers s n).poly.base)
    (output : u.readReg64 .x22 = (buffers s n).dest)
    (len : u.mem.canWrite (u.readReg64 .x23 + 131216#64) 8 = true)
    (space : u.mem.canWrite (u.readReg64 .x23 + 131224#64) 8 = true) :
    let v := runDecoded (prepareLincomb ++ [lincombCall]) u
    LincombArgs base s v n ∧ v.sp = localStack s ∧ v.status = .Running ∧
    v.mem = headerMem u ∧ v.readReg64 .lr = base + 156#64 ∧
    v.readReg64 .x22 = (buffers s n).dest ∧ v.readReg64 .x24 = (buffers s n).point.base := by
  dsimp only
  rw [run_append,prepare_lincomb_effect u len space]
  have site : (lincombReady u).pc = base + BitVec.ofNat 64 arm64LincombCall := by
    simp only [lincombReady,State.setPC]
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,lincombCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64LincombCall + BitVec.ofInt 64
      (arm64LincombDelta - arm64LincombCall) = lincombBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x19,Reg.x22,Reg.x23] at points poly output
  refine ⟨⟨rfl,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,State.setMem,
    RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.lr,
    live,lincombReady,pc,stack,points,poly,output,G1Lincomb.ARM64.request,BitVec.add_assoc]
  all_goals simp only [buffers,Buffers.combination,Buffers.poly,Buffers.length,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.ARM64
