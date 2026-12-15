import Proofs.Secp256k1LiftX.RISCVPowerBounds

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.BlsFp6Mul.RISCV64 (view_register)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Secp256k1.ModPow.RISCV64 (stack destination)

theorem Invocation.run_power {base : BitVec 64} {s : CPU} (c : Invocation base s) {u v : CPU} {trace}
    (path : Replay (imagesAt base) s trace v)
    (e : Engine base s u (before (keyX s) 4))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 4))
    (entry : EnteredCall 4 base u v) :
    ∃ (t : CPU) (child : Crypto.Secp256k1.ModPow.RISCV64.Invocation (powerBase base)),
      Replay (imagesAt base) v child.trace t ∧ Engine base s t (afterCall (keyX s) 4) ∧
      t.pc = base + BitVec.ofNat 64 (linkOffset 4) ∧
      child.cpu = powerView base v ∧ Crypto.Secp256k1.ModPow.RISCV64.initialExponent child.cpu = LiftX.exponent := by
  obtain ⟨ready, modEq, zEq, exponentEq⟩ := c.power_ready path e site entry
  let z := left (keyX s) 4
  have modulus : Crypto.Secp256k1.ModPow.RISCV64.initialModulus ready.invocation.cpu = prime := by
    change (readLimbs (powerView base v).mem ((powerView base v).reg 12)).value = _
    simpa only [powerView, view_register, view_limbs] using modEq
  have source : Crypto.Secp256k1.ModPow.RISCV64.initialBase ready.invocation.cpu = z := by
    change (readLimbs (powerView base v).mem ((powerView base v).reg 10)).value = _
    simpa only [powerView, view_register, view_limbs] using zEq
  have exp : Crypto.Secp256k1.ModPow.RISCV64.initialExponent ready.invocation.cpu = LiftX.exponent := by
    change (readLimbs (powerView base v).mem ((powerView base v).reg 11)).value = _
    simpa only [powerView, view_register, view_limbs] using exponentEq
  obtain ⟨t, power, done⟩ := execute_power v ready.invocation z rfl modulus source exp
  have addr := e.regs.addresses 4 site entry
  have sp : v.reg 2 = s.reg 2 - 304#64 := by
    rw [entry.stack,e.regs.stack,locals_base]
  have childStack : stack v = regionSlice (stackBuffer s) 0 240 := by
    change stackRegion (v.reg 2) 240 = regionSlice (stackRegion (s.reg 2) 544) 0 240
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2 - 304#64 - 240#64, 240⟩ : Region) = ⟨s.reg 2 - 544#64, 240⟩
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
  rw [dest] at written
  refine ⟨t, ready.invocation, power, ⟨?_, e.frame.update c.storage_valid changed,
    Storage.Modifies.completed c.storage_valid 4 (keyX s) changed e.holds written⟩,
    done.pc.trans entry.link, rfl, exp⟩
  constructor
  · exact done.stack.trans (entry.stack.trans e.regs.stack)
  · exact done.input.trans (entry.input.trans e.regs.input)
  · exact done.output.trans (entry.output.trans e.regs.output)
  · exact done.r27.trans (entry.pool.trans e.regs.pool)
  · exact done.tag.trans (entry.tag.trans e.regs.tag)

end Crypto.Secp256k1.LiftX.RISCV64
