import Proofs.BlsFpSqrt.RISCVSquareCall

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Poly1305.RISCV64 (Replay execute loaded CodeGrants fragment_replay)
open Crypto.BlsFpPow.RISCV64 (ReadSame result_preserves result_saved result_words result_right_left)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint regionSlice_valid)
open Crypto.ARM64.Imported (allPerm_true_iff)

def squareValue (s : CPU) : Nat :=
  let root := Fp.powNat (toFp (inputValue s)) exponent
  fromFp (root * root)

structure Squared {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = base + 56#64
  stack : out.reg 2#5 = (candidateArea c.cpu).base
  input : out.reg 18#5 = (inputArea c.cpu).base
  output : out.reg 9#5 = (outputArea c.cpu).base
  value : (readLimbs out.mem (squareArea c.cpu).base).value = squareValue c.cpu
  candidate : (readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  permission : ∀ p, out.mem.perm p = c.cpu.mem.perm p
  read : ∀ p n, c.cpu.mem.canRead p n = true → out.mem.canRead p n = true
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.cells p = (powerEntry base c.cpu).mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 16000 in
theorem square_serial {base : Addr} {c : Invocation base} {s : CPU} (pow : Powered c s)
    (code : loaded Crypto.BlsFpMul.riscvInstructions (calleeBase base 1) (squareEntry base s))
    (placement : ChunkCodePlacement Crypto.BlsFpMul.riscvInstructions (calleeBase base 1) (squareEntry base s).mem) :
    ∃ out events, Replay Crypto.BlsFpMul.riscvInstructions (calleeBase base 1) (squareEntry base s)
      Crypto.BlsFpMul.RISCV64.code events out ∧ Squared c s out := by
  let entry := squareEntry base s
  have args := square_entry pow
  have regions := footprints pow
  have ids := square_regions pow
  obtain ⟨answer, effect⟩ := Crypto.BlsFpMul.RISCV64.serial_effect entry (square_inputs pow)
  have rights : CodeGrants Crypto.BlsFpMul.riscvInstructions (calleeBase base 1) entry := by
    refine ⟨?_, ?_⟩
    · unfold calleeBase
      rw [BitVec.toNat_add]
      have pc := c.codeAligned
      change ((base.toNat + (BitVec.ofInt 64 (targetDelta 1)).toNat) % 2 ^ 64) % 2 = 0
      have even : (BitVec.ofInt 64 (targetDelta 1)).toNat % 2 = 0 := by decide +kernel
      omega
    · apply (allPerm_true_iff _ _ _ _).mpr
      intro i fits
      exact (allPerm_true_iff _ _ _ _).mp placement.executable i (by omega)
  have atSite : entry.pc = calleeBase base 1 + BitVec.ofNat 64 0 := by simpa using args.pc
  obtain ⟨events, run⟩ := fragment_replay Crypto.BlsFpMul.RISCV64.image_checked atSite code rights
    (Crypto.BlsFpMul.RISCV64.call_grants _ (square_data pow))
  have native := result_right_left effect regions
  rw [ids.2.2.1, ids.2.2.2.1, args.mem, pow.value] at native
  have observed := result_words effect
  rw [ids.2.1] at observed
  let out := execute Crypto.BlsFpMul.RISCV64.code entry
  have memory (x : Addr) (stack : ¬(productStack c.cpu).Contains x) (result : ¬(squareArea c.cpu).Contains x) :
      out.mem.cells x = s.mem.cells x := by
    have world := result_preserves effect regions x (fun h => stack (ids.1 ▸ h)) (fun h => result (ids.2.1 ▸ h))
    rw [args.mem] at world
    exact world
  have values : ReadSame out.mem s.mem (candidateArea c.cpu) := by
    intro x h
    apply memory
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 928 80 1008 48 c.frame_valid
        (by decide) (by change 1008 + 48 ≤ 1216; decide) x ⟨yes, h⟩
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 1008 48 1056 48 c.frame_valid
        (by decide) (by change 1056 + 48 ≤ 1216; decide) x ⟨h, yes⟩
  have returnPC : out.pc = base + 56#64 := by
    have link : entry.reg (1 : Crypto.RISCV64.Reg) = base + 56#64 := args.link
    rw [effect.pc, link]
    have even : (base + 56#64).toNat % 2 = 0 := by
      rw [BitVec.toNat_add]
      change ((base.toNat + 56) % 2 ^ 64) % 2 = 0
      have align := c.codeAligned
      omega
    exact Crypto.Poly1305.RISCV64.align_link _ even
  refine ⟨out, events, run, ⟨returnPC, effect.stack.trans (args.stack.trans (candidate_address c.cpu).symm),
    (result_saved effect regions 18 (by decide)).trans args.savedInput,
    (result_saved effect regions 9 (by decide)).trans args.savedOutput, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [observed, native]
    exact (Crypto.BlsFpPow.encoded_product _ _).symm
  · rw [values.limbs (regionSlice_valid _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide))
      (by change 48 ≤ 48; decide)]
    exact pow.value
  · intro p
    rw [Crypto.BlsFpPow.RISCV64.Replay.keeps_perm run p, args.mem, pow.permission]
  · intro p n grant
    apply poly_read run
    rw [args.mem]
    exact pow.read p n grant
  · intro p inside
    apply Eq.trans _ (pow.saved p inside)
    apply memory
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 928 80 1104 104 c.frame_valid
        (by decide) (by change 1104 + 104 ≤ 1216; decide) p ⟨yes, inside⟩
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 1056 48 1104 104 c.frame_valid
        (by decide) (by change 1104 + 104 ≤ 1216; decide) p ⟨yes, inside⟩
  · intro p away
    apply Eq.trans _ (pow.frame p away)
    apply memory
    · exact fun yes => away (regionSlice_inside _ _ _ c.frame_valid (by change 928 + 80 ≤ 1216; decide) _ yes)
    · exact fun yes => away (regionSlice_inside _ _ _ c.frame_valid (by change 1056 + 48 ≤ 1216; decide) _ yes)

end Crypto.BlsFpSqrt.RISCV64
