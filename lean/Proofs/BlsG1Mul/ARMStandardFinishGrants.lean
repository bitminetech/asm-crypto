import Proofs.BlsG1Mul.ARMStandardInitGrants
import Proofs.BlsG1Mul.ARMStandardFinishInfinity

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion)

structure FinishGrants (s : State) : Prop where
  first : WordGrants s.mem (pool s 0xc91c#64) (destination s 144) 6
  second : WordGrants (finishInitX s).mem (pool (finishInitX s) 0xc8f8#64) (destination (finishInitX s) 192) 6
  zeros : ∀ i : Fin 6, (finishInitY s).mem.canWrite ((finishInitY s).sp + (240#12).zeroExtend 64 +
    BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem finish_grants {base : Word} {s : State}
    (pc : s.pc = base+316#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (code : AddCode base s) : FinishGrants s := by
  let x := finishInitX s
  let y := finishInitY s
  have shape := initSlot_facts s work.valid
  have inside := initSlot_inside s work.valid
  have poolX : pool s 0xc91c#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base s 316 0xc91c#64 (by simp) pc
  have validX : (copyRegion (destination s 144) 3).Valid := by simpa [copyRegion,destination,initSlotX] using shape.1
  have insideX : ∀ p, (copyRegion (destination s 144) 3).Contains p → (activeStack s).Contains p := by
    simpa [copyRegion,destination,initSlotX] using inside.1
  have first := one_ready (base := base) (site := 316) (delta := 0xc91c#64) (off := 144)
    one_sites.2.2.2.2.1 pc loaded live work code poolX validX insideX
  obtain ⟨pathX, xsp, xlive, xpc, _, _, xwork, xcode, _⟩ := first
  change x.sp = s.sp at xsp
  change x.pc = s.pc+36#64 at xpc
  have xPC : x.pc = base+352#64 := by rw [xpc,pc,BitVec.add_assoc]; rfl
  have poolY : pool x 0xc8f8#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base x 352 0xc8f8#64 (by simp) xPC
  have validY : (copyRegion (destination x 192) 3).Valid := by simpa [copyRegion,destination,initSlotY,xsp] using shape.2.1
  have insideY : ∀ p, (copyRegion (destination x 192) 3).Contains p → (activeStack x).Contains p := by
    simpa [copyRegion,destination,initSlotY,activeStack,xsp] using inside.2.1
  have second := one_ready (base := base) (site := 352) (delta := 0xc8f8#64) (off := 192)
    one_sites.2.2.2.2.2 xPC (pathX.keeps_code loaded) (xlive.trans live) xwork xcode poolY validY insideY
  obtain ⟨_, ysp, _, _, _, _, ywork, _, _⟩ := second
  change y.sp = x.sp at ysp
  have ySP : y.sp = s.sp := ysp.trans xsp
  have validZ : (copyRegion (destination y 240) 3).Valid := by simpa [copyRegion,destination,initSlotZ,ySP] using shape.2.2.1
  have insideZ : ∀ p, (copyRegion (destination y 240) 3).Contains p → (activeStack y).Contains p := by
    simpa [copyRegion,destination,initSlotZ,activeStack,ySP] using inside.2.2
  exact ⟨one_grants work code poolX validX insideX, one_grants xwork xcode poolY validY insideY,
    zero_grants ywork validZ insideZ⟩


#print axioms finish_grants
end Crypto.BlsG1Mul.ARM64.Standard
