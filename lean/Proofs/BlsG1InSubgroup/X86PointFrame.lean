import Proofs.BlsG1InSubgroup.X86ScalarComplete
import Proofs.BlsFp2Mul.ScalarMemory
import Reference.BlsFpSqrt

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (readPoint pointValue point_value pointRegion coordinates decode)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000

theorem read_point_frame {m n : Arm64.Memory} {p : Val}
    (valid : (pointRegion p).Valid)
    (glue : ∀ a, (pointRegion p).Contains a → m.cells a = n.cells a) :
    readPoint m p = readPoint n p := by
  have read (off : Nat) (fits : off + 48 ≤ 144) :
      Crypto.BlsFpNeg.ARM64.readWords m (p + BitVec.ofNat 64 off) =
        Crypto.BlsFpNeg.ARM64.readWords n (p + BitVec.ofNat 64 off) := by
    have slot : fieldRegion (p + BitVec.ofNat 64 off) = slice (pointRegion p) off 48 := rfl
    exact read_field_agree _ (slot.symm ▸ slice_valid _ _ _ valid fits (by decide))
      (fun a h => glue a (slice_inside _ _ _ valid fits (by decide) a (slot ▸ h)))
  have hx := read 0 (by decide)
  simp only [BitVec.add_zero] at hx
  unfold readPoint
  rw [hx,read 48 (by decide),read 96 (by decide)]

private theorem fp_bound (a : Fp) : fromFp a < Crypto.BlsFpNeg.modulus := a.lt

private theorem canonical_decode (a : Fp) : toFp (fromFp a) = a :=
  Crypto.BlsFpSqrt.fromFp_injective (Crypto.BlsFpSqrt.from_toFp (fromFp a) (fp_bound a))

attribute [local irreducible] readPoint fromFp toFp
set_option maxHeartbeats 1200000 in
theorem point_value_to_coordinates {m : Arm64.Memory} {p : Val} {q : G1 Fp}
    (observed : pointValue m p = coordinates q) :
    Crypto.BlsG1Neg.Valid (readPoint m p) ∧ decode (readPoint m p) = q := by
  rw [point_value] at observed
  unfold coordinates at observed
  have x := congrArg Prod.fst observed
  have y := congrArg (fun p => p.2.1) observed
  have z := congrArg (fun p => p.2.2) observed
  change ofLE (readPoint m p).x = fromFp q.x at x
  change ofLE (readPoint m p).y = fromFp q.y at y
  change ofLE (readPoint m p).z = fromFp q.z at z
  refine ⟨?_,?_⟩
  · change ofLE (readPoint m p).x < _ ∧ ofLE (readPoint m p).y < _ ∧ ofLE (readPoint m p).z < _
    rw [x,y,z]
    exact ⟨fp_bound q.x,fp_bound q.y,fp_bound q.z⟩
  · unfold decode
    simp only [x,y,z,canonical_decode]

theorem Invocation.input_after {adx : Bool} {base : Val} (c : Invocation adx base)
    {t : Cpu} {events : List Event} (path : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events t) :
    readPoint (byteView t.mem) (c.cpu.regs.get .rdi) =
      readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi) := by
  apply read_point_frame c.inputValid
  intro p inside
  have noStore : ¬c.clipped.writable p := by
    rintro ⟨_,whereTo⟩
    rcases whereTo with dest | stack
    · exact c.inputOutput _ ⟨inside,dest⟩
    · exact c.inputStack _ ⟨inside,slice_inside _ _ _ c.stackValid (by change 2280 ≤ 2288; decide)
        (by decide) _ stack⟩
  have frame := path.keeps_unwritable p noStore
  simp only [byteView,Arm64.Memory.ofFn,frame]

#print axioms Invocation.input_after
#print axioms point_value_to_coordinates

end Crypto.BlsG1InSubgroup.X86_64
