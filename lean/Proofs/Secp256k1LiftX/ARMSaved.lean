import Proofs.Secp256k1LiftX.ARMEngine
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (frameMem enteredState writeWords_outside)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)

theorem saved_base (s : State) : (savedArea s).base = s.sp - 96#64 := by
  change s.sp - 480#64 + 384#64 = _
  bv_omega

theorem local_base (s : State) : (localsArea s).base = s.sp - 288#64 := by
  change s.sp - 480#64 + 192#64 = _
  bv_omega

theorem Invocation.saved_valid {base : BitVec 64} {s : State} (c : Invocation base s) : (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.stackRead.valid (by exact Nat.le_refl 480)

structure Saved (s u : State) : Prop where
  stack : u.sp = (localsArea s).base
  input : u.readReg64 .x0 = (inputBuffer s).base
  output : u.readReg64 .x1 = (outputBuffer s).base
  pc : u.pc = s.pc + 32#64
  outside : ∀ p, ¬(savedArea s).Contains p → u.mem.cells p = s.mem.cells p
  live : u.status = .Running
  memory : u.mem = frameMem s 96#64

theorem Invocation.save_effect {base : BitVec 64} {s : State} (c : Invocation base s) :
    opened s = reserveLocals (enteredState s 96#64) 192 := by
  apply enter_caller
  · exact beq_iff_eq.mpr (mask_aligned s.sp c.stackAlignment)
  · exact mask_aligned _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 96 c.stackAlignment (by decide)
      (by have := c.stackAvailable; omega))
  · intro i
    rw [← saved_base]
    exact Crypto.ARM64.Imported.caller_region_write _ _ c.saved_valid
      (fun p h => c.stackWrite.write p (c.storage_valid.saved p h))
      _ _ (by change _ ≤ 96; have := i.isLt; omega)

theorem Invocation.saved {base : BitVec 64} {s : State} (c : Invocation base s) : Saved s (opened s) := by
  rw [c.save_effect]
  refine ⟨?_,rfl,rfl,?_,?_,c.live,rfl⟩
  · rw [local_base]
    change s.sp - 96#64 - 192#64 = _
    rw [BitVec.sub_sub]; rfl
  · change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]; rfl
  · intro p outside
    have delta := caller_outside_delta _ c.saved_valid p outside
    rw [saved_base] at delta
    exact writeWords_outside _ _ _ 12 p delta

theorem Invocation.saved_frame {base : BitVec 64} {s : State} (c : Invocation base s) :
    (storage base s).Frame (opened s).mem s.mem (opened s).mem :=
  ⟨fun p h _ => c.saved.outside p (mt (c.storage_valid.saved p) h),fun _ _ => rfl⟩

end Crypto.Secp256k1.LiftX.ARM64
