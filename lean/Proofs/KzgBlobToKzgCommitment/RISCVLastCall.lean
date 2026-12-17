import Proofs.KzgBlobToKzgCommitment.RISCVCompression
import Proofs.KzgBlobToKzgCommitment.RISCVArguments
import Proofs.KzgBlobToKzgCommitment.RISCVDispatch

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

open Crypto.HMACSHA256 (regionSlice)

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

private theorem preserve_compress (v : CPU) (i : Reg) (d : i ≠ 1#5) :
    (compressCall.step v).reg i = v.reg i := by
  unfold compressCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_compress {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 124#64) (stack : u.reg 2#5 = localStack s)
    (point : u.reg 22#5 = (buffers s n).point.base)
    (output : u.reg 20#5 = (buffers s n).dest) :
    let v := runCode (prepareCompress ++ [compressCall]) u
    CompressArgs base s v n ∧ v.reg 2#5 = localStack s ∧
    v.mem = u.mem ∧ v.reg 1#5 = base + 132#64 := by
  dsimp only
  rw [run_append,prepare_compress_effect]
  have site : (compressReady u).pc = base + BitVec.ofNat 64 riscvCompressCall := by
    change u.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := compress_edge site
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  refine ⟨⟨edge.1,?_,?_⟩,?_,edge.2.2,edge.2.1⟩
  all_goals simp (config := {decide := true}) [preserve_compress]
  all_goals simp (config := {decide := true}) [compressReady,reg_advance,reg_put,stack,point,output]
  all_goals try simp only [buffers,Buffers.combination,Buffers.poly,Buffers.length,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
