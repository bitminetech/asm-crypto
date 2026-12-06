import Proofs.Ed25519ScalarReduce.X86LowerEntry
import Proofs.Ed25519ScalarReduce.X86Multiply

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase)

abbrev lowerEntry (base : Val) (s : Cpu) := Site.lowerProduct.called base (beforeFirst s)

structure ProductGeometry (base : Val) (cpu child : Cpu) (leftOff rightOff resultOff : Nat) : Prop where
  scratch : ScalarMul.X86_64.scratchRegion child = regionSlice (scratchRegion cpu) 0 48
  stack : ScalarMul.X86_64.stackRegion child = regionSlice (scratchRegion cpu) 0 56
  link : ScalarMul.X86_64.linkRegion child = regionSlice (scratchRegion cpu) 48 8
  left : ScalarMul.X86_64.leftRegion child = regionSlice (scratchRegion cpu) leftOff 32
  right : ScalarMul.X86_64.rightRegion child = regionSlice (poolRegion base) rightOff 32
  table : ScalarMul.X86_64.tableRegion child = poolRegion base
  result : ScalarMul.X86_64.resultRegion child = regionSlice (scratchRegion cpu) resultOff 32

theorem Invocation.lower_geometry {base : Val} (call : Invocation base) :
    ProductGeometry base call.cpu (lowerEntry base call.cpu) 56 72 120 := by
  let s := beforeFirst call.cpu
  obtain ⟨_, stack, left, right, table, out, _, _, _, _⟩ := call.first_arguments
  have state := Site.lowerProduct.call_state base s
  have sp : (lowerEntry base call.cpu).regs.get .rsp = call.cpu.regs.get .rsp - 192#64 := by
    rw [show (lowerEntry base call.cpu).regs.get .rsp = s.regs.get .rsp - 8#64 from state.1, stack]
    change call.cpu.regs.get .rsp - 184#64 - 8#64 = call.cpu.regs.get .rsp - 192#64
    bv_omega
  have saved : savedBase (lowerEntry base call.cpu) = (scratchRegion call.cpu).base := by
    change (lowerEntry base call.cpu).regs.get .rsp - 48#64 = call.cpu.regs.get .rsp - 240#64
    rw [sp]
    bv_omega
  have snapBase : (snapshotRegion call.cpu).base = (scratchRegion call.cpu).base + 56#64 := by
    change call.cpu.regs.get .rsp - 184#64 = call.cpu.regs.get .rsp - 240#64 + 56#64
    bv_omega
  constructor
  · simp only [ScalarMul.X86_64.scratchRegion, regionSlice, saved, BitVec.add_zero]
  · simp only [ScalarMul.X86_64.stackRegion, regionSlice, saved, BitVec.add_zero]
  · unfold ScalarMul.X86_64.linkRegion regionSlice
    rw [sp]
    congr 1
    change call.cpu.regs.get .rsp - 192#64 = call.cpu.regs.get .rsp - 240#64 + 48#64
    bv_omega
  · unfold ScalarMul.X86_64.leftRegion regionSlice
    rw [state.2.1 .rdi (by decide), left, snapBase]
  · unfold ScalarMul.X86_64.rightRegion regionSlice
    rw [state.2.1 .rsi (by decide), right]
    rfl
  · unfold ScalarMul.X86_64.tableRegion
    rw [state.2.1 .rdx (by decide), table]
    rfl
  · unfold ScalarMul.X86_64.resultRegion regionSlice
    rw [state.2.1 .rcx (by decide), out, snapBase]
    congr 1
    bv_omega

private theorem mod16_sub (p : Val) (n : Nat) (size : n < 2 ^ 64) (multiple : n % 16 = 0) :
    (p - BitVec.ofNat 64 n).toNat % 16 = p.toNat % 16 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod]
  have addBack : 2 ^ 64 - n + n = 2 ^ 64 := Nat.sub_add_cancel size.le
  have residue : (2 ^ 64 - n + n) % 16 = (2 ^ 64 : Nat) % 16 := congrArg (· % 16) addBack
  rw [Nat.add_mod (2 ^ 64 - n) n 16, multiple, Nat.add_zero, Nat.mod_mod] at residue
  rw [residue, show (2 ^ 64 : Nat) % 16 = 0 from by decide, Nat.zero_add, Nat.mod_mod]

private theorem mod8_add (p : Val) (n : Nat) :
    (p + BitVec.ofNat 64 n).toNat % 8 = (p.toNat % 8 + n % 8) % 8 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]

theorem Invocation.lower_alignment {base : Val} (call : Invocation base) :
    let s := lowerEntry base call.cpu
    (s.regs.get .rsp).toNat % 16 = 8 ∧
    (ScalarMul.X86_64.leftRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.rightRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.resultRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.tableRegion s).base.toNat % 8 = 0 := by
  let s := lowerEntry base call.cpu
  have locations := call.lower_geometry
  have sp : s.regs.get .rsp = call.cpu.regs.get .rsp - BitVec.ofNat 64 192 := by
    change (lowerEntry base call.cpu).regs.get .rsp = _
    rw [(Site.lowerProduct.call_state base (beforeFirst call.cpu)).1, call.first_arguments.2.1]
    change call.cpu.regs.get .rsp - 184#64 - 8#64 = call.cpu.regs.get .rsp - 192#64
    bv_omega
  have stack : (scratchRegion call.cpu).base.toNat % 8 = 0 := by
    change (call.cpu.regs.get .rsp - BitVec.ofNat 64 240).toNat % 8 = 0
    rw [← Nat.mod_mod_of_dvd (call.cpu.regs.get .rsp - BitVec.ofNat 64 240).toNat (by decide : 8 ∣ 16),
      mod16_sub _ _ (by decide) (by decide), call.alignedStack]
  refine ⟨?_, ?_, ?_, ?_, locations.table ▸ call.poolAligned⟩
  · rw [sp, mod16_sub _ _ (by decide) (by decide), call.alignedStack]
  · rw [locations.left]
    change ((scratchRegion call.cpu).base + BitVec.ofNat 64 56).toNat % 8 = 0
    rw [mod8_add, stack]
  · rw [locations.right]
    change ((poolRegion base).base + BitVec.ofNat 64 72).toNat % 8 = 0
    rw [mod8_add, call.poolAligned]
  · rw [locations.result]
    change ((scratchRegion call.cpu).base + BitVec.ofNat 64 120).toNat % 8 = 0
    rw [mod8_add, stack]

end Crypto.Ed25519.ScalarReduce.X86_64
