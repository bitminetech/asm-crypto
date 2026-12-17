import Proofs.KzgComputeKzgProof.RISCVCallPaths
import Proofs.KzgComputeKzgProof.RISCVDecodeImage
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.RISCV64

open Crypto.HMACSHA256 (regionSlice)

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

private theorem preserve_decode (v : CPU) (i : Reg) (d : i ≠ 1#5) :
    (decodeCall.step v).reg i = v.reg i := by
  unfold decodeCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_decode {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 74#64) (stack : u.reg 2#5 = localStack s)
    (setup : u.reg 9#5 = (buffers s n).settings)
    (dest : u.reg 21#5 = (buffers s n).dest)
    (poly : u.reg 23#5 = (buffers s n).poly.base)
    (z : u.reg 19#5 = (buffers s n).z)
    (y : u.reg 22#5 = (buffers s n).y) :
    let v := runCode (prepareDecode ++ [decodeCall]) u
    DecodeArgs base s v n ∧ v.reg 2#5 = localStack s ∧
    v.mem = u.mem ∧ v.reg 1#5 = base + 90#64 ∧
    v.reg 9#5 = (buffers s n).settings ∧
    v.reg 21#5 = (buffers s n).dest ∧
    v.reg 23#5 = (buffers s n).poly.base ∧
    v.reg 22#5 = (buffers s n).y ∧
    v.reg 24#5 = (buffers s n).scalar.base := by
  dsimp only
  rw [run_append,prepare_decode_effect]
  have site : (decodeReady u).pc = base + BitVec.ofNat 64 riscvDecodeCall := by
    change u.pc + 12#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := decode_edge site
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  refine ⟨⟨edge.1,?_,?_⟩,?_,edge.2.2,edge.2.1,?_⟩
  all_goals simp (config := {decide := true}) [preserve_decode]
  all_goals simp (config := {decide := true}) [decodeReady,reg_advance,reg_put,stack,setup,dest,poly,z,y]
  all_goals try simp only [buffers,Buffers.encoded,Buffers.poly,Buffers.scalar,Buffers.answer,Buffers.value,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.RISCV64
