import Proofs.BlsMillerAdd.Native
import Proofs.BlsMiller.Copy
import Proofs.BlsFp2Sqrt.Montgomery

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512
namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller
open Crypto.BlsG2Double (pointValue readPoint decode representative bytes_value)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp2)

variable {l : Layout} {m n u out : Arm64.Memory}

theorem state_preserved (steps : PlanExecution l stages m n) (v : l.Valid) :
    readPoint n l.t = readPoint m l.t := by
  have x := steps.untouched v (k := .x) (by change 0 + 96 ≤ 288; decide) (by decide +kernel)
  have y := steps.untouched v (k := .y) (by change 96 + 96 ≤ 288; decide) (by decide +kernel)
  have z := steps.untouched v (k := .z) (by change 192 + 96 ≤ 288; decide) (by decide +kernel)
  change readFp2 n (l.t + 0#64) = readFp2 m (l.t + 0#64) at x
  change readFp2 n (l.t + 96#64) = readFp2 m (l.t + 96#64) at y
  change readFp2 n (l.t + 192#64) = readFp2 m (l.t + 192#64) at z
  rw [BitVec.add_zero] at x
  unfold readPoint
  rw [x, y, z]

theorem affine_preserved (steps : PlanExecution l stages m n) (v : l.Valid) (add : l.addition = true) :
    readQ n l.q = readQ m l.q := by
  have x := steps.untouched v (k := .qx)
    (by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank, add]) (by decide +kernel)
  have y := steps.untouched v (k := .qy)
    (by simp [Layout.fits, Layout.bank, Slot.index, Slot.bank, add]) (by decide +kernel)
  change readFp2 n (l.q + 0#64) = readFp2 m (l.q + 0#64) at x
  change readFp2 n (l.q + 96#64) = readFp2 m (l.q + 96#64) at y
  rw [BitVec.add_zero] at x
  unfold readQ
  rw [x, y]

def one : BlsG2Double.Pair := (2^384 % modulus, 0)

theorem montgomery_one : toFp2 one = Fp2.one := by
  have repr : fromFp2 Fp2.one = one := by decide +kernel
  rw [← repr]
  simp only [toFp2, fromFp2, BlsFp2Sqrt.roundtrip]

/-- Concrete layout immediately before entering the G2 addition child. -/
structure Staged (l : Layout) (n u : Arm64.Memory) : Prop where
  xy : Copied n u l.q l.work 24
  oneZ : (readFp2 u (l.work + 192#64)).values = one
  original : Copied n u l.t (l.work + 288#64) 36

theorem Staged.z (st : Staged l n u) :
    representative (readPoint u l.work).z = one :=
  (bytes_value _).trans st.oneZ

theorem Staged.decode_right (st : Staged l n u) :
    decode (readPoint u l.work) =
    ⟨(readQ n l.q).decode.1, (readQ n l.q).decode.2, Fp2.one⟩ := by
  have xyz : decode (readPoint u l.work) =
      ⟨(readQ u l.work).decode.1, (readQ u l.work).decode.2,
       toFp2 (representative (readPoint u l.work).z)⟩ := rfl
  rw [xyz, st.xy.affine, st.z, montgomery_one]

theorem Staged.canonical (st : Staged l n u) (steps : PlanExecution l stages m n)
    (v : l.Valid) (add : l.addition = true) (h : Inputs l m) :
    BlsG2Neg.Valid (readPoint u (l.work + 288#64)) ∧ BlsG2Neg.Valid (readPoint u l.work) := by
  rw [st.original.point, state_preserved steps v]
  refine ⟨h.state, ?_⟩
  have xy := st.xy.affine.trans (affine_preserved steps v add)
  have vx : BlsG2Neg.ValidCoordinate (readQ u l.work).x := by rw [xy]; exact h.qx add
  have vy : BlsG2Neg.ValidCoordinate (readQ u l.work).y := by rw [xy]; exact h.qy add
  have vz (a : BlsFp2Add.Element) (ha : representative a = one) : BlsG2Neg.ValidCoordinate a := by
    have ep : BlsFp6Mul.reduced (representative a) := by rw [ha]; unfold BlsFp6Mul.reduced; decide +kernel
    exact ⟨ep.1, ep.2⟩
  exact ⟨vx, vy, vz _ st.z⟩

theorem written_result (v : l.Valid) (add : l.addition = true) (h : Inputs l m)
    (steps : PlanExecution l stages m n) (st : Staged l n u)
    (lineFrame : ∀ p, (l.bank .line).Contains p → out.cells p = n.cells p)
    (sum : pointValue out l.t =
      BlsG2Add.reference (readPoint u (l.work + 288#64)) (readPoint u l.work)) :
    pointValue out l.line = (result l m).line ∧ pointValue out l.t = (result l m).point := by
  refine ⟨(BlsG2Add.memory_point_agrees (v.valid .line) lineFrame).trans
    (native_line_result add v h steps), ?_⟩
  apply sum.trans
  apply native_sum _ _ (st.original.point.trans (state_preserved steps v))
  rw [st.decode_right, affine_preserved steps v add]

#print axioms state_preserved
#print axioms affine_preserved
#print axioms montgomery_one
#print axioms Staged.z
#print axioms Staged.decode_right
#print axioms Staged.canonical
#print axioms written_result

end Crypto.BlsMillerAdd
