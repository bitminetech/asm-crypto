import Proofs.Secp256k1LiftX.ARMPowerBounds

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.BlsFp12Mul.ARM64 (view_reg)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1.ModPow.ARM64 (stack destination)

theorem Invocation.run_power {base : BitVec 64} {s : State} (c : Invocation base s) {u v : State} {trace}
    (path : LinkedExecution (imageAt base) s trace v)
    (e : Engine base s u (before (keyX s) 4))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 4))
    (entry : EnteredCall 4 base u v) :
    ∃ (t : State) (child : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base)),
      LinkedExecution (imageAt base) v child.trace t ∧ Engine base s t (afterCall (keyX s) 4) ∧
      t.pc = base + BitVec.ofNat 64 (linkOffset 4) ∧
      child.cpu = powerView base v ∧ Crypto.Secp256k1.ModPow.ARM64.exponentInput child.cpu = LiftX.exponent := by
  obtain ⟨ready, modEq, zEq, exponentEq⟩ := c.power_ready path e site entry
  let z := left (keyX s) 4
  have modulus : Crypto.Secp256k1.ModPow.ARM64.modulusValue ready.invocation.cpu = prime := by
    change (readLimbs (powerView base v).mem ((powerView base v).readReg64 .x2)).value = _
    simpa only [powerView, view_reg, view_limbs] using modEq
  have source : Crypto.Secp256k1.ModPow.ARM64.originalBase ready.invocation.cpu = z := by
    change (readLimbs (powerView base v).mem ((powerView base v).readReg64 .x0)).value = _
    simpa only [powerView, view_reg, view_limbs] using zEq
  have exp : Crypto.Secp256k1.ModPow.ARM64.exponentInput ready.invocation.cpu = LiftX.exponent := by
    change (readLimbs (powerView base v).mem ((powerView base v).readReg64 .x1)).value = _
    simpa only [powerView, view_reg, view_limbs] using exponentEq
  obtain ⟨t, power, done⟩ := execute_power v ready.invocation z rfl modulus source exp
  have addr := e.regs.addresses 4 site entry
  have sp : v.sp = s.sp - 288#64 := by
    rw [entry.stack,e.regs.stack,locals_base]
  have childStack : stack v = regionSlice (stackBuffer s) 0 192 := by
    change stackRegion v.sp 192 = regionSlice (stackRegion s.sp 480) 0 192
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.sp - 288#64 - 192#64, 192⟩ : Region) = ⟨s.sp - 480#64, 192⟩
    rw [BitVec.sub_sub]
    rfl
  have dest : destination v = (work s).slot (plan 4).result := by
    unfold destination
    rw [addr.result]
    rfl
  have changed : (storage base s).Modifies t.mem u.mem (plan 4).result := by
    intro p outside apart
    rw [← entry.memory]
    apply done.memory
    change ¬((stack v).Contains p ∨ (destination v).Contains p)
    rw [childStack,dest]
    exact fun hit => hit.elim outside apart
  have written := done.value
  rw [addr.result] at written
  refine ⟨t, ready.invocation, power, ⟨?_, e.frame.update c.storage_valid changed,
    Storage.Modifies.completed c.storage_valid 4 (keyX s) changed e.holds written⟩,
    done.pc.trans entry.link, rfl, exp⟩
  constructor
  · exact done.frame.stack.trans (entry.stack.trans e.regs.stack)
  · exact done.frame.input.trans (entry.input.trans e.regs.input)
  · exact done.frame.output.trans (entry.output.trans e.regs.output)
  · exact done.frame.x28.trans (entry.pool.trans e.regs.pool)
  · exact done.frame.modulus.trans (entry.tag.trans e.regs.tag)
  · exact done.live

end Crypto.Secp256k1.LiftX.ARM64
