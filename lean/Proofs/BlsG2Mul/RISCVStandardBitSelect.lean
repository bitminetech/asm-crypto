import Proofs.BlsG2Mul.RISCVStandardBitEffect
import Proofs.BlsG2Mul.RISCVStandardSelectPoint

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsG2Double (pointValue)
open Crypto.Baseline (Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

def scratchRegion (s : CPU) : Region := ⟨s.reg 2#5 + 288#64, 288⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 20#5, 288⟩
def chosen (s : CPU) : CPU := selectPrefix (execute bitArgs s) 36

theorem chosen_point (s : CPU) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (dv : (scratchRegion s).Valid) (sv : (inputRegion s).Valid)
    (apart : (scratchRegion s).Disjoint (inputRegion s)) :
    pointValue (chosen s).mem (s.reg 2#5 + 288#64) =
      if (readLimbs s.mem (s.reg 18#5)).value.testBit i.val
      then pointValue s.mem (s.reg 20#5) else pointValue s.mem (s.reg 2#5 + 288#64) := by
  let mid := execute bitArgs s
  let bit := (readLimbs s.mem (s.reg 18#5)).value.testBit i.val
  have effect := bit_effect s i index
  have md : (dstRegion mid).Valid := by simpa [dstRegion, scratchRegion, mid, effect.1] using dv
  have ms : (srcRegion mid).Valid := by simpa [srcRegion, inputRegion, mid, effect.2.1] using sv
  have sep : (dstRegion mid).Disjoint (srcRegion mid) := by
    simpa [dstRegion, srcRegion, scratchRegion, inputRegion, mid, effect.1, effect.2.1] using apart
  have result := selected_point mid bit effect.2.2.1 effect.2.2.2.1 md ms sep
  simpa [chosen, mid, bit, effect.1, effect.2.1, effect.2.2.2.2.1] using result

theorem chosen_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 136#64) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (scalarAccess : (Access.read (Crypto.P256.PointMul.RISCV64.scalarLimb s i) .double).permitted s.mem = true)
    (rights : ∀ j < 36,
      (Access.read (s.reg 2#5 + 288#64 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true ∧
      (Access.read (s.reg 20#5 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 2#5 + 288#64 + BitVec.ofNat 64 (8 * j)) .double).permitted s.mem = true) :
    Replay (imagesAt entry) s
      (observations bitArgs s ++ selectTrace (execute bitArgs s) 36) (chosen s) := by
  let mid := execute bitArgs s
  have effect := bit_effect s i index
  have first := bit_replay entry s loaded executable pc i index scalarAccess
  have nextpc : mid.pc = entry.pc + 170#64 := by
    change (execute bitArgs s).pc = _
    rw [effect.2.2.2.2.2, pc]
    bv_omega
  have nextRights : ∀ j < 36,
      (Access.read (mid.reg 28#5 + BitVec.ofNat 64 (8 * j)) .double).permitted mid.mem = true ∧
      (Access.read (mid.reg 29#5 + BitVec.ofNat 64 (8 * j)) .double).permitted mid.mem = true ∧
      (Access.write (mid.reg 28#5 + BitVec.ofNat 64 (8 * j)) .double).permitted mid.mem = true := by
    intro j hj
    have h := rights j hj
    change (Access.read ((execute bitArgs s).reg 28#5 + _) .double).permitted _ = true ∧ _
    rw [effect.1, effect.2.1, effect.2.2.2.2.1]
    exact h
  have second := select_prefix_replay entry mid (first.keeps_code loaded)
    (first.keeps_exec executable) nextpc effect.2.2.1 nextRights 36 (by decide)
  exact first.append second

#print axioms chosen_replay
#print axioms chosen_point
end Crypto.BlsG2Mul.Standard.RISCV64
