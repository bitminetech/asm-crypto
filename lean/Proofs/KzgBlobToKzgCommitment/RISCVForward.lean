import Proofs.KzgBlobToKzgCommitment.RISCVCombination
import Proofs.KzgBlobToKzgCommitment.RISCVArguments
import Proofs.KzgBlobToKzgCommitment.RISCVDispatch

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

open Crypto.HMACSHA256 (regionSlice)

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

private theorem reg_after_memory (u : CPU) (m : Arm64.Memory) (r : Reg) : (u.write m).reg r = u.reg r := rfl
private theorem pc_after_memory (u : CPU) (m : Arm64.Memory) : (u.write m).pc = u.pc := rfl

private theorem preserve_lincomb (v : CPU) (i : Reg) (d : i ≠ 1#5) :
    (lincombCall.step v).reg i = v.reg i := by
  unfold lincombCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_lincomb {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 70#64) (stack : u.reg 2#5 = localStack s)
    (points : u.reg 9#5 = (buffers s n).settings)
    (poly : u.reg 21#5 = (buffers s n).poly.base)
    (output : u.reg 20#5 = (buffers s n).dest) :
    let v := runCode (prepareLincomb ++ [lincombCall]) u
    LincombArgs base s v n ∧ v.reg 2#5 = localStack s ∧
    v.mem = headerMem u ∧ v.reg 1#5 = base + 124#64 ∧
    v.reg 20#5 = (buffers s n).dest ∧ v.reg 22#5 = (buffers s n).point.base := by
  dsimp only
  rw [run_append,prepare_lincomb_effect]
  have site : (lincombReady u).pc = base + BitVec.ofNat 64 riscvLincombCall := by
    simp only [lincombReady,pc_after_memory,Crypto.RISCV64.pc_advance,Crypto.RISCV64.pc_put]
    rw [pc,BitVec.add_assoc]
    rfl
  have mem : (lincombReady u).mem = headerMem u := by simp only [lincombReady,CPU.write]
  have edge := lincomb_edge site
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  refine ⟨⟨edge.1,?_⟩,?_,edge.2.2.trans mem,edge.2.1,?_,?_⟩
  all_goals simp (config := {decide := true}) [G1Lincomb.RISCV64.request,preserve_lincomb]
  all_goals simp (config := {decide := true}) [lincombReady,reg_after_memory,reg_advance,reg_put,stack,points,poly,output]
  all_goals try simp only [buffers,Buffers.combination,Buffers.poly,Buffers.length,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
