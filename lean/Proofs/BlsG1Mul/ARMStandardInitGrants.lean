import Proofs.BlsG1Mul.ARMStandardInfinityReady
import Proofs.BlsG1Mul.ARMInitTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (WordGrants copyRegion)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem one_grants {base : Word} {s : State} {off : BitVec 12} {delta : Word}
    (work : Workspace s) (code : AddCode base s)
    (poolEq : pool s delta = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base)
    (slotValid : (copyRegion (destination s off) 3).Valid)
    (slotInside : ∀ p, (copyRegion (destination s off) 3).Contains p → (activeStack s).Contains p) :
    WordGrants s.mem (pool s delta) (destination s off) 6 := by
  intro i hi
  constructor
  · rw [poolEq]
    exact caller_region_read _ _ code.oneValid code.oneRead _ _ (by change 8 * i + 8 ≤ 48; omega)
  · exact caller_region_write _ _ slotValid (fun p hit => work.write p (slotInside p hit)) _ _
      (by change 8 * i + 8 ≤ 48; omega)

theorem zero_grants {s : State} {off : BitVec 12} (work : Workspace s)
    (slotValid : (copyRegion (destination s off) 3).Valid)
    (slotInside : ∀ p, (copyRegion (destination s off) 3).Contains p → (activeStack s).Contains p) :
    ∀ i : Fin 6, s.mem.canWrite (s.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  exact caller_region_write _ _ slotValid (fun p hit => work.write p (slotInside p hit)) _ _
    (by change 8 * i.val + 8 ≤ 48; have := i.isLt; omega)

theorem init_grants {base : Word} {s : State}
    (pc : s.pc = base+148#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (code : AddCode base s) : InitGrants s := by
  let x := initX s
  let y := initY s
  have shape := initSlot_facts s work.valid
  have inside := initSlot_inside s work.valid
  have poolX : pool s 0xc9c4#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base s 148 0xc9c4#64 (by simp) pc
  have validX : (copyRegion (destination s 144) 3).Valid := by simpa [copyRegion,destination,initSlotX] using shape.1
  have insideX : ∀ p, (copyRegion (destination s 144) 3).Contains p → (activeStack s).Contains p := by
    simpa [copyRegion,destination,initSlotX] using inside.1
  have first := one_ready (base := base) (site := 148) (delta := 0xc9c4#64) (off := 144)
    one_sites.2.2.1 pc loaded live work code poolX validX insideX
  obtain ⟨pathX, xsp, xlive, xpc, _, _, xwork, xcode, _⟩ := first
  change x.sp = s.sp at xsp
  change x.pc = s.pc+36#64 at xpc
  have xPC : x.pc = base+184#64 := by rw [xpc,pc,BitVec.add_assoc]; rfl
  have poolY : pool x 0xc9a0#64 = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base :=
    one_pool_address base x 184 0xc9a0#64 (by simp) xPC
  have validY : (copyRegion (destination x 192) 3).Valid := by simpa [copyRegion,destination,initSlotY,xsp] using shape.2.1
  have insideY : ∀ p, (copyRegion (destination x 192) 3).Contains p → (activeStack x).Contains p := by
    simpa [copyRegion,destination,initSlotY,activeStack,xsp] using inside.2.1
  have second := one_ready (base := base) (site := 184) (delta := 0xc9a0#64) (off := 192)
    one_sites.2.2.2.1 xPC (pathX.keeps_code loaded) (xlive.trans live) xwork xcode poolY validY insideY
  obtain ⟨_, ysp, _, _, _, _, ywork, _, _⟩ := second
  change y.sp = x.sp at ysp
  have ySP : y.sp = s.sp := ysp.trans xsp
  have validZ : (copyRegion (destination y 240) 3).Valid := by simpa [copyRegion,destination,initSlotZ,ySP] using shape.2.2.1
  have insideZ : ∀ p, (copyRegion (destination y 240) 3).Contains p → (activeStack y).Contains p := by
    simpa [copyRegion,destination,initSlotZ,activeStack,ySP] using inside.2.2
  exact ⟨one_grants work code poolX validX insideX, one_grants xwork xcode poolY validY insideY,
    zero_grants ywork validZ insideZ⟩

#print axioms init_grants
end Crypto.BlsG1Mul.ARM64.Standard
