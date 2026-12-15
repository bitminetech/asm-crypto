import Proofs.Secp256k1LiftX.X86PowerBounds

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.ModPow.X86_64 (stack destination)

theorem Invocation.run_power {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace v)
    (e : Engine base s u (before (keyX s) 4))
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset 4))
    (entry : EnteredCall 4 base u v) :
    ∃ (t : Cpu) (child : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base)),
      LinkedReplay (family base) a v child.trace t ∧ Engine base s t (afterCall (keyX s) 4) ∧
      t.rip = base + BitVec.ofNat 64 (linkOffset 4) ∧
      child.cpu = v ∧ Crypto.Secp256k1.ModPow.X86_64.initialExp child.cpu = LiftX.exponent := by
  obtain ⟨ready, modEq, zEq, exponentEq⟩ := c.power_ready path e site entry
  let z := left (keyX s) 4
  let t := ready.invocation.returned
  obtain ⟨power, done⟩ := execute_power ready.invocation a z rfl modEq zEq exponentEq
  have addr := e.regs.addresses 4 site entry
  have sp : v.regs.get .rsp = s.regs.get .rsp - 256#64 := by
    rw [entry.stack,e.regs.stack,locals_base,BitVec.sub_sub]
    rfl
  have childStack : stack v = regionSlice (stackBuffer s) 0 208 := by
    change stackRegion (v.regs.get .rsp) 208 = regionSlice (stackRegion (s.regs.get .rsp) 464) 0 208
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.regs.get .rsp - 256#64 - 208#64, 208⟩ : Region) = ⟨s.regs.get .rsp - 464#64, 208⟩
    rw [BitVec.sub_sub]
    rfl
  have dest : destination v = (work s).slot (plan 4).result := by
    unfold destination
    rw [addr.result]
    rfl
  have changed : (storage base s).Modifies (byteView t.mem) (byteView u.mem) (plan 4).result := by
    intro p outside apart
    have narrow : ¬(stack v).Contains p := by
      rw [childStack]
      change ¬(nestedStack s).Contains p at outside
      unfold nestedStack at outside
      unfold regionSlice Region.Contains at outside ⊢
      simp only [BitVec.toNat_ofNat] at outside ⊢
      omega
    have same := done.memory p narrow (dest.symm ▸ apart)
    change t.mem.read p = v.mem.read p at same
    refine Eq.trans ?_ (c.link_outside e.regs entry p outside)
    change (Arm64.Memory.ofFn t.mem.read).cells p = _
    simp only [byteView,Arm64.Memory.ofFn,same]
  have written := done.value
  change (readLimbs t.mem (destination v).base).value = _ at written
  rw [dest,native_read_view] at written
  refine ⟨t, ready.invocation, power, ⟨?_, e.frame.update c.storage_valid changed,
    Storage.Modifies.completed c.storage_valid 4 (keyX s) changed e.holds written⟩,
    done.pc.trans entry.link, rfl, exponentEq⟩
  constructor
  · change t.regs.get .rsp = _
    rw [show t.regs.get .rsp = v.regs.get .rsp + 8#64 from done.stack,entry.stack,BitVec.sub_add_cancel,e.regs.stack]
  · exact done.input.trans (entry.input.trans e.regs.input)
  · exact done.output.trans (entry.output.trans e.regs.output)
  · exact done.modulus.trans (entry.pool.trans e.regs.pool)
  · exact done.r12.trans (entry.tag.trans e.regs.tag)
  · exact done.live

end Crypto.Secp256k1.LiftX.X86_64
