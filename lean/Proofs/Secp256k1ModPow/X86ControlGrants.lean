import Proofs.Secp256k1ModPow.X86RoundGrants

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses move move_effect)
open Crypto.X25519.Invert.X86_64 (selectLimb select_limb_effect shiftImmediate_keeps shiftByCL testLowBit)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4700000 in
theorem exponent_access {s : Cpu} (i : Fin 256) (live : s.ms = none) (index : s.regs.get .r13 = BitVec.ofNat 64 i.val) :
    localAccesses (step selectLimb (step (move .rax .r13) s)) exponentLoad =
      some [⟨false, exponentAddress s i, 8⟩] := by
  let first := step (move .rax .r13) s
  let addr := step selectLimb first
  have moved := move_effect s .rax .r13 live
  have firstLive : first.ms = none := (congrArg Cpu.ms moved).trans live
  obtain ⟨selected, _, _, _, _⟩ := select_limb_effect first firstLive
  have chosen : addr.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    have val : first.regs.get .rax = BitVec.ofNat 64 i.val := by
      change (step (move .rax .r13) s).regs.get .rax = _
      rw [moved, Regs.get_set_same, index]
    have finite : ∀ j : Fin 256, BitVec.ofNat 64 j.val >>> 6 = BitVec.ofNat 64 (j.val / 64) := by decide +kernel
    exact selected.trans ((congrArg (fun x : Val => x >>> 6) val).trans (finite i))
  have pointer : addr.regs.get .rbp = s.regs.get .rbp := by
    have before : first.regs.get .rbp = s.regs.get .rbp := by
      change (step (move .rax .r13) s).regs.get .rbp = _
      rw [moved, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)]
    exact (shiftImmediate_keeps first firstLive .rbp (by decide)).trans before
  have actual : exponentOperand.addr addr (addr.rip + 5#64) = exponentAddress s i := by
    simp only [exponentOperand, Ea.addr, Ea.offset, pointer, chosen, Scale.toVal, exponentAddress,
      Bool.false_eq_true, if_false]
    change (_ + BitVec.ofNat 64 (i.val / 64) * 8#64) + 0#64 = _
    rw [BitVec.add_zero, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  change some [DataAccess.mk false (exponentOperand.addr addr (addr.rip + 5#64)) 8] = _
  rw [actual]

theorem gate_grants {a : Authority} {s : Cpu} (r : RoundAccess a s) (g : RoundLayout s) (i : Fin 256)
    (live : s.ms = none) (index : s.regs.get .r13 = BitVec.ofNat 64 i.val) : DataGrants a examineBit s := by
  have span : 8 * (i.val / 64) + 8 ≤ (publicExponent s).bytes := by
    change 8 * (i.val / 64) + 8 ≤ 32
    have := i.isLt
    omega
  have allowed : DataPermitted a ⟨false, exponentAddress s i, 8⟩ :=
    checked_access false g.exponent r.exponentRead (8 * (i.val / 64)) 8 span
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[_], exponent_access i live index, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  intro x found
  obtain rfl := List.mem_singleton.mp found
  exact allowed

theorem latch_grants (a : Authority) (s : Cpu) : DataGrants a latch s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

end Crypto.Secp256k1.ModPow.X86_64
