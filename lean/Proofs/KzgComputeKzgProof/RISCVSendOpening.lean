import Proofs.KzgComputeKzgProof.RISCVCallPaths
import Proofs.KzgComputeKzgProof.RISCVOpeningMap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.RISCV64

open Crypto.HMACSHA256 (regionSlice)

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

private theorem preserve_opening (v : CPU) (i : Reg) (d : i ≠ 1#5) :
    (openingCall.step v).reg i = v.reg i := by
  unfold openingCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_opening {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 92#64) (stack : u.reg 2#5 = localStack s)
    (setup : u.reg 9#5 = (buffers s n).settings)
    (dest : u.reg 21#5 = (buffers s n).dest)
    (poly : u.reg 23#5 = (buffers s n).poly.base)
    (y : u.reg 22#5 = (buffers s n).y)
    (scalar : u.reg 24#5 = (buffers s n).scalar.base) :
    let v := runCode (prepareOpening ++ [openingCall]) u
    OpeningArgs base s v n ∧ v.reg 2#5 = localStack s ∧
    v.mem = u.mem ∧ v.reg 1#5 = base + 114#64 ∧
    v.reg 21#5 = (buffers s n).dest ∧
    v.reg 22#5 = (buffers s n).y ∧
    v.reg 24#5 = (buffers s n).scalar.base := by
  dsimp only
  rw [run_append,prepare_opening_effect]
  have site : (openingReady u).pc = base + BitVec.ofNat 64 riscvOpeningCall := by
    change u.pc + 18#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := opening_edge site
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  refine ⟨⟨edge.1,?_,?_,?_,?_,?_,?_⟩,?_,edge.2.2,edge.2.1,?_⟩
  all_goals simp (config := {decide := true}) [preserve_opening]
  all_goals simp (config := {decide := true}) [openingReady,reg_advance,reg_put,stack,setup,dest,poly,y,scalar]
  all_goals try simp only [buffers,Buffers.encoded,Buffers.poly,Buffers.scalar,Buffers.answer,Buffers.value,Buffers.arena,Buffers.scratch,
    Buffers.point,Buffers.output,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeKzgProof.RISCV64
