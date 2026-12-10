import Proofs.BlsG1Mul.ARMStandardZeroReady
import Proofs.BlsG1Mul.InfinityCoordinates
import Proofs.BlsG1Mul.ARMStandardEntryGeometry
import Proofs.BlsG1Mul.ARMStandardInfinityInit
import Proofs.BlsG1Mul.ARMStandardPool
import Proofs.BlsG1AddAffine.CopyValues
import Proofs.BlsG1Mul.ARMStandardInitSites

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (copyRegion)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open EthLib.Cryptography.Bls (Fp G1)

def entryInitX (s : State) := runDecoded (oneCode 0xca2c#64 0) s
def entryInitY (s : State) := runDecoded (oneCode 0xca08#64 48) (entryInitX s)
def entryInitZ (s : State) := runDecoded (zeroCode 96) (entryInitY s)

theorem entry_infinity_ready {base : Word} {s : State}
    (pc : s.pc = base+44#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (code : AddCode base s) :
    ∃ events, LinkedExecution base s events (entryInitZ s) ∧
      pointValue (entryInitZ s).mem (s.sp) = coordinates (G1.zero : G1 Fp) ∧
      (entryInitZ s).sp = s.sp ∧ (entryInitZ s).pc = base+132#64 ∧ (entryInitZ s).status = .Running ∧
      RegisterFrame nativeSaved s (entryInitZ s) ∧ Workspace (entryInitZ s) ∧ AddCode base (entryInitZ s) ∧
      ∀ p, ¬(accRegion s).Contains p → (entryInitZ s).mem.cells p = s.mem.cells p := by
  let x := entryInitX s
  let y := entryInitY s
  let z := entryInitZ s
  have shape := entrySlot_facts s work.valid
  have inside := entrySlot_inside s work.valid
  have accValid := (workspace_regions s work.valid).1
  have poolX : pool s 0xca2c#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base s 44 0xca2c#64 (by simp) pc
  have first := one_ready (base := base) (site := 44) (delta := 0xca2c#64) (off := 0)
    one_sites.1 pc loaded live work code poolX
    (by simpa [copyRegion, destination, entrySlotX] using shape.1)
    (by simpa [copyRegion, destination, entrySlotX] using inside.1)
  obtain ⟨pathX, xsp, xlive, xpc, xregs, xvalue, xwork, xcode, xframe⟩ := first
  change x.sp = s.sp at xsp
  change x.pc = s.pc+36#64 at xpc
  have xPC : x.pc = base+80#64 := by rw [xpc,pc,BitVec.add_assoc]; rfl
  have poolY : pool x 0xca08#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base x 80 0xca08#64 (by simp) xPC
  have second := one_ready (base := base) (site := 80) (delta := 0xca08#64) (off := 48)
    one_sites.2.1 xPC (pathX.keeps_code loaded) (xlive.trans live) xwork xcode poolY
    (by simpa [copyRegion, destination, entrySlotY, xsp] using shape.2.1)
    (by simpa [copyRegion, destination, entrySlotY, activeStack, xsp] using inside.2.1)
  obtain ⟨pathY, ysp, ylive, ypc, yregs, yvalue, ywork, ycode, yframe⟩ := second
  change y.sp = x.sp at ysp
  change y.pc = x.pc+36#64 at ypc
  have ySP : y.sp = s.sp := ysp.trans xsp
  have yPC : y.pc = base+116#64 := by rw [ypc,xPC,BitVec.add_assoc]; rfl
  have third := zero_ready (base := base) (site := 116) (off := 96)
    zero_sites.1 yPC ((pathX.append pathY).keeps_code loaded) (ylive.trans (xlive.trans live)) ywork ycode
    (by simpa [copyRegion, destination, entrySlotZ, ySP] using shape.2.2.1)
    (by simpa [copyRegion, destination, entrySlotZ, activeStack, ySP] using inside.2.2)
  obtain ⟨pathZ, zsp, zlive, zpc, zregs, zvalue, zwork, zcode, zframe⟩ := third
  change z.sp = y.sp at zsp
  change z.pc = y.pc+16#64 at zpc
  have regionY : copyRegion (destination x 48) 3 = slice (accRegion s) 48 48 := by
    simp [copyRegion, destination, accRegion, pointRegion, slice, xsp, BitVec.add_assoc]
  have regionZ : copyRegion (destination y 96) 3 = slice (accRegion s) 96 48 := by
    simp [copyRegion, destination, accRegion, pointRegion, slice, ySP, BitVec.add_assoc]
  have yFrame (p : Word) (away : ¬(slice (accRegion s) 48 48).Contains p) : y.mem.cells p = x.mem.cells p :=
    yframe p (by rwa [regionY])
  have zFrame (p : Word) (away : ¬(slice (accRegion s) 96 48).Contains p) : z.mem.cells p = y.mem.cells p :=
    zframe p (by rwa [regionZ])
  have carryX := Crypto.BlsG1AddAffine.field_outside_slice accValid (0 : Fin 3) (1 : Fin 3) (by decide) yFrame
  have finalX := Crypto.BlsG1AddAffine.field_outside_slice accValid (0 : Fin 3) (2 : Fin 3) (by decide) zFrame
  have finalY := Crypto.BlsG1AddAffine.field_outside_slice accValid (1 : Fin 3) (2 : Fin 3) (by decide) zFrame
  change fieldValue y.mem (s.sp+0#64) = fieldValue x.mem (s.sp+0#64) at carryX
  change fieldValue z.mem (s.sp+0#64) = fieldValue y.mem (s.sp+0#64) at finalX
  change fieldValue z.mem (s.sp+48#64) = fieldValue y.mem (s.sp+48#64) at finalY
  simp only [BitVec.add_zero] at carryX finalX
  change fieldValue x.mem (s.sp+0#64) = _ at xvalue
  rw [BitVec.add_zero] at xvalue
  have yAddr : destination x 48 = s.sp+48#64 := by simp [destination, xsp, BitVec.add_assoc]
  rw [yAddr] at yvalue
  have zAddr : destination y 96 = s.sp+96#64 := by simp [destination, ySP, BitVec.add_assoc]
  rw [zAddr] at zvalue
  have value : pointValue z.mem (s.sp) = coordinates (G1.zero : G1 Fp) := by
    rw [Crypto.BlsG1Mul.infinity_coordinates]
    change (fieldValue z.mem (s.sp), fieldValue z.mem (s.sp+48#64),
      fieldValue z.mem (s.sp+96#64)) = _
    exact Prod.ext (finalX.trans (carryX.trans xvalue)) (Prod.ext (finalY.trans yvalue) zvalue)
  have frame (p : Word) (away : ¬(accRegion s).Contains p) : z.mem.cells p = s.mem.cells p := by
    have regionX : copyRegion (destination s 0) 3 = slice (accRegion s) 0 48 := by
      simp [copyRegion, destination, accRegion, pointRegion, slice, BitVec.add_assoc]
    have xaway : ¬(copyRegion (destination s 0) 3).Contains p := by
      intro hit; apply away
      exact Crypto.BlsFp12Conjugate.slice_inside (accRegion s) 0 48 accValid (by change 0 + 48 ≤ 144; decide) (by decide) p (by rwa [← regionX])
    have ya : ¬(slice (accRegion s) 48 48).Contains p := fun hit => away
      (Crypto.BlsFp12Conjugate.slice_inside _ _ _ accValid (by change _ ≤ 144; decide) (by decide) p hit)
    have za : ¬(slice (accRegion s) 96 48).Contains p := fun hit => away
      (Crypto.BlsFp12Conjugate.slice_inside _ _ _ accValid (by change _ ≤ 144; decide) (by decide) p hit)
    exact (zFrame p za).trans ((yFrame p ya).trans (xframe p xaway))
  refine ⟨(decodedEvents (oneCode 0xca2c#64 0) s ++ decodedEvents (oneCode 0xca08#64 48) x) ++
    decodedEvents (zeroCode 96) y, (pathX.append pathY).append pathZ, value, zsp.trans ySP, ?_,
    zlive.trans (ylive.trans (xlive.trans live)), (xregs.trans yregs).trans zregs, zwork, zcode, frame⟩
  rw [zpc,yPC,BitVec.add_assoc]; rfl

#print axioms entry_infinity_ready
end Crypto.BlsG1Mul.ARM64.Standard
