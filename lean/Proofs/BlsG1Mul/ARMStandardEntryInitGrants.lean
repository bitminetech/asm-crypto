import Proofs.BlsG1Mul.ARMStandardInitGrants
import Proofs.BlsG1Mul.ARMStandardEntryInfinity

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion)

structure EntryInitGrants (s : State) : Prop where
  first : WordGrants s.mem (pool s 0xca2c#64) (destination s 0) 6
  second : WordGrants (entryInitX s).mem (pool (entryInitX s) 0xca08#64) (destination (entryInitX s) 48) 6
  zeros : ∀ i : Fin 6, (entryInitY s).mem.canWrite ((entryInitY s).sp + (96#12).zeroExtend 64 +
    BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem entry_init_grants {base : Word} {s : State}
    (pc : s.pc = base+44#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (code : AddCode base s) : EntryInitGrants s := by
  let x := entryInitX s
  let y := entryInitY s
  have shape := entrySlot_facts s work.valid
  have inside := entrySlot_inside s work.valid
  have poolX : pool s 0xca2c#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base s 44 0xca2c#64 (by simp) pc
  have validX : (copyRegion (destination s 0) 3).Valid := by simpa [copyRegion,destination,entrySlotX] using shape.1
  have insideX : ∀ p, (copyRegion (destination s 0) 3).Contains p → (activeStack s).Contains p := by
    simpa [copyRegion,destination,entrySlotX] using inside.1
  have first := one_ready (base := base) (site := 44) (delta := 0xca2c#64) (off := 0)
    one_sites.1 pc loaded live work code poolX validX insideX
  obtain ⟨pathX, xsp, xlive, xpc, _, _, xwork, xcode, _⟩ := first
  change x.sp = s.sp at xsp
  change x.pc = s.pc+36#64 at xpc
  have xPC : x.pc = base+80#64 := by rw [xpc,pc,BitVec.add_assoc]; rfl
  have poolY : pool x 0xca08#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base x 80 0xca08#64 (by simp) xPC
  have validY : (copyRegion (destination x 48) 3).Valid := by simpa [copyRegion,destination,entrySlotY,xsp] using shape.2.1
  have insideY : ∀ p, (copyRegion (destination x 48) 3).Contains p → (activeStack x).Contains p := by
    simpa [copyRegion,destination,entrySlotY,activeStack,xsp] using inside.2.1
  have second := one_ready (base := base) (site := 80) (delta := 0xca08#64) (off := 48)
    one_sites.2.1 xPC (pathX.keeps_code loaded) (xlive.trans live) xwork xcode poolY validY insideY
  obtain ⟨_, ysp, _, _, _, _, ywork, _, _⟩ := second
  change y.sp = x.sp at ysp
  have ySP : y.sp = s.sp := ysp.trans xsp
  have validZ : (copyRegion (destination y 96) 3).Valid := by simpa [copyRegion,destination,entrySlotZ,ySP] using shape.2.2.1
  have insideZ : ∀ p, (copyRegion (destination y 96) 3).Contains p → (activeStack y).Contains p := by
    simpa [copyRegion,destination,entrySlotZ,activeStack,ySP] using inside.2.2
  exact ⟨one_grants work code poolX validX insideX, one_grants xwork xcode poolY validY insideY,
    zero_grants ywork validZ insideZ⟩


#print axioms entry_init_grants
end Crypto.BlsG1Mul.ARM64.Standard
