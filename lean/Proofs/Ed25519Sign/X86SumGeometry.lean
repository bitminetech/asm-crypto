import Proofs.Ed25519Sign.X86Reduction
import Proofs.Ed25519ScalarAdd.X86Ambient

namespace Crypto.Ed25519.Sign.X86_64.Sum

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.Ed25519.ScalarReduce.X86_64 (poolRegion)
open Crypto.Ed25519.ScalarAdd.X86_64.Standard
  (leftRegion rightRegion resultRegion modulusRegion linkRegion)

abbrev address (base : Val) := childBase base .scalarAdd

theorem code_place (base : Val) :
    Crypto.Ed25519.ScalarReduce.X86_64.Text.address (Reduction.address base) .addition = address base := by
  simp only [Crypto.Ed25519.ScalarReduce.X86_64.Text.address, childBase, BitVec.add_assoc]
  rfl

theorem dispatch_shape (base : Val) (s : Cpu)
    (pc : s.rip = base + 281#64) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let t := childEntry .scalarAdd s
    t.rip = address base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ t.ms = none ∧
    t.regs.get .rdi = s.regs.get .rsp + 256#64 ∧
    t.regs.get .rsi = s.regs.get .rsp + 128#64 ∧
    t.regs.get .rdx = s.regs.get .r12 ∧
    t.regs.get .rcx = s.regs.get .rbp + 32#64 := by
  have args := dispatch_child .scalarAdd base s pc live
  rw [child_dispatch_model .scalarAdd base s pc live target]
  simp only [setup_live .scalarAdd s live, Regs.get_set_same, true_and,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdx),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rcx)]
  exact ⟨congrArg Prod.fst args, congrArg (fun a => a.2.1) args,
    congrArg (fun a => a.2.2.1) args, congrArg (fun a => a.2.2.2) args⟩

theorem regions (base : Val) (initial s : Cpu)
    (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (table : s.regs.get .r12 = modulusBase base)
    (dest : s.regs.get .rbp = initial.regs.get .rdx)
    (pc : s.rip = base + 281#64) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let t := childEntry .scalarAdd s
    linkRegion t = regionSlice (frame initial) 1168 8 ∧
    leftRegion t = regionSlice (frame initial) 1432 32 ∧
    rightRegion t = regionSlice (frame initial) 1304 32 ∧
    modulusRegion 136 t = poolRegion (Reduction.address base) ∧
    resultRegion t = regionSlice (signatureRegion initial) 32 32 := by
  obtain ⟨_, sp, _, left, right, tab, out⟩ := dispatch_shape base s pc live target
  let stack := initial.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1712) :
      regionSlice (frame initial) off len = ⟨stack - BitVec.ofNat 64 (1712 - off), len⟩ :=
    stackRegion_slice stack 1712 off len within
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [linkRegion, sp, parentStack, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [leftRegion, left, parentStack, slice 1432 32 (by decide)]
    congr 1
    change stack - 536#64 + 256#64 = stack - 280#64
    bv_omega
  · rw [rightRegion, right, parentStack, slice 1304 32 (by decide)]
    congr 1
    change stack - 536#64 + 128#64 = stack - 408#64
    bv_omega
  · rw [modulusRegion, tab, table, Reduction.pool_layout]
  · rw [resultRegion, out, dest]
    rfl

#print axioms regions

end Crypto.Ed25519.Sign.X86_64.Sum
