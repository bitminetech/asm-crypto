import Proofs.Secp256k1LiftX.ARMRoute

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)

theorem Invocation.accept {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace known}
    (path : LinkedExecution (imageAt base) s trace u) (e : Engine base s u known)
    (site : u.pc = base + 440#64) :
    let v := runDecoded [successStatus] u
    LinkedExecution (imageAt base) u (phaseTrace .success u) v ∧ Engine base s v known ∧
      v.readReg64 .x0 = 0#64 ∧ v.pc = base + 444#64 := by
  let v := runDecoded [successStatus] u
  have effect : v.mem = u.mem ∧ v.readReg64 .x0 = 0#64 ∧ v.pc = u.pc + 4#64 ∧
      v.sp = u.sp ∧ v.readReg64 .x20 = u.readReg64 .x20 ∧ v.readReg64 .x19 = u.readReg64 .x19 ∧
      v.readReg64 .x28 = u.readReg64 .x28 ∧ v.readReg64 .x21 = u.readReg64 .x21 ∧ v.status = .Running := by
    unfold v
    simp [successStatus, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC,Arm64.State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,e.regs.live]
  obtain ⟨memory,status,next,stack,input,output,pool,tag,live⟩ := effect
  refine ⟨c.block path comparison_image.2 site live,?_,status,?_⟩
  · exact ⟨⟨stack.trans e.regs.stack,input.trans e.regs.input,output.trans e.regs.output,pool.trans e.regs.pool,
      tag.trans e.regs.tag,live⟩, by rw [memory]; exact e.frame, by rw [memory]; exact e.holds⟩
  · rw [next,site,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.ARM64
