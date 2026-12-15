import Proofs.Secp256k1LiftX.RISCVRoute

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (Op scalar data_grants_of_events dataEvents)

theorem Invocation.accept {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace known}
    (path : Replay (imagesAt base) s trace u) (e : Engine base s u known)
    (site : u.pc = base + 680#64) :
    let v := execute [successStatus] u
    Replay (imagesAt base) u (phaseTrace .success u) v ∧ Engine base s v known ∧
      v.reg 10 = 0#64 ∧ v.pc = base + 682#64 := by
  let v := execute [successStatus] u
  have effect : v.mem = u.mem ∧ v.reg 10 = 0#64 ∧ v.pc = u.pc + 2#64 ∧
      v.reg 2 = u.reg 2 ∧ v.reg 18 = u.reg 18 ∧ v.reg 9 = u.reg 9 ∧
      v.reg 27 = u.reg 27 ∧ v.reg 19 = u.reg 19 := by
    unfold v
    simp [execute,successStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, CPU.put, CPU.reg]
  obtain ⟨memory,status,next,stack,input,output,pool,tag⟩ := effect
  refine ⟨c.block path (show checkedBlock 680 [successStatus] = true by decide +kernel) site (by apply data_grants_of_events; change ∀ x ∈ ([] : List Crypto.RISCV64.Access), _; simp),?_,status,?_⟩
  · exact ⟨⟨stack.trans e.regs.stack,input.trans e.regs.input,output.trans e.regs.output,pool.trans e.regs.pool,
      tag.trans e.regs.tag⟩, by rw [memory]; exact e.frame, by rw [memory]; exact e.holds⟩
  · rw [next,site,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.RISCV64
