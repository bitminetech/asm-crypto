import Proofs.KzgComputeKzgProof.RISCVCallPaths
import Proofs.KzgComputeKzgProof.RISCVEncodeImage
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.RISCV64

open Crypto.HMACSHA256 (regionSlice)

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

private theorem preserve_encode (v : CPU) (i : Reg) (d : i ≠ 1#5) :
    (encodeCall.step v).reg i = v.reg i := by
  unfold encodeCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_encode {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 124#64) (stack : u.reg 2#5 = localStack s)
    (y : u.reg 22#5 = (buffers s n).y)
    (scalar : u.reg 24#5 = (buffers s n).scalar.base) :
    let v := runCode (prepareEncode ++ [encodeCall]) u
    EncodeArgs base s v n ∧ v.reg 2#5 = localStack s ∧
    v.mem = u.mem ∧ v.reg 1#5 = base + 134#64 := by
  dsimp only
  rw [run_append,prepare_encode_effect]
  have site : (encodeReady u).pc = base + BitVec.ofNat 64 riscvEncodeCall := by
    change u.pc + 6#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := encode_edge site
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  refine ⟨⟨edge.1,?_,?_⟩,?_,edge.2.2,edge.2.1⟩
  all_goals simp (config := {decide := true}) [preserve_encode]
  all_goals simp (config := {decide := true}) [encodeReady,reg_advance,reg_put,stack,y,scalar]
  all_goals try simp only [buffers,Buffers.encoded,Buffers.poly,Buffers.scalar,Buffers.answer,Buffers.value,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.RISCV64
