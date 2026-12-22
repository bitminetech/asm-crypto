import Proofs.Secp256k1Sign.ARMEntry
import Proofs.Secp256k1ECDH.ARMRejected

namespace Crypto.Secp256k1.Sign.ARM64

open SignImage.ARM64 (instructions)
open ECDH.ARM64 (keeps_status)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.HMACSHA256 (regionSlice_valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_word restoreState restoreRegs
  savedRegister restored_register decodedEvents)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000


def rejected (s : State) := runDecoded closing (tested s)

attribute [local irreducible] runDecoded

structure Rejected (s t : State) : Prop where
  status : t.readReg64 .x0 = 4#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p
  live : t.status = .Running


private theorem close_frame {base : BitVec 64} {s u : State} (c : Initial base s)
    (g : Decision base s u) : Rejected s (runDecoded closing u) := by
  have stack := g.stack
  have frameAt : u.sp + 1008#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((u.sp + 1008#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable (i : Fin 12) :
      u.mem.canRead (u.sp + 1008#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt, g.memory]
    apply frame_can_read c
    have fits : 1008 + 8 * i.val + 8 ≤ (frame s).bytes := by
      change 1008 + 8 * i.val + 8 ≤ 1104
      have := i.isLt
      omega
    have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
    change s.mem.canRead ((frame s).base + 1008#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
    rw [show (frame s).base + 1008#64 = s.sp - 96#64 from spills_base s] at access
    exact access
  have serial : runDecoded closing u = restoreState (releaseLocals u 1008) 96#64 :=
    leave_caller u 1008 aligned readable
  have atSaved (i : Fin 12) :
      u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [g.memory, (framed_effect c).memory, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  constructor
  · rw [serial, keeps_status]
    exact g.code
  · rw [serial]
    change u.mem.read64 (u.sp + 1008#64 + 8#64) = _
    rw [frameAt]
    exact atSaved ⟨1, by decide⟩
  · rw [serial]
    change u.sp + 1008#64 + 96#64 = s.sp
    rw [frameAt]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [serial, restored_register]
    change u.mem.read64 (u.sp + 1008#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [frameAt]
    exact atSaved i
  · intro p away
    rw [serial]
    change u.mem.cells p = s.mem.cells p
    rw [g.memory]
    exact framed_outside c p away
  · rw [serial]
    exact g.live


theorem rejected_returns {base : BitVec 64} {s : State} (c : Initial base s)
    (bad : valid (inputValue s) = false) :
    (tested s).pc = base + 1448#64 ∧ Rejected s (rejected s) := by
  have g := decision c
  refine ⟨?_, close_frame c g⟩
  rw [g.pc, bad]
  rfl

def program (os : SignImage.ARM64.System) (base : BitVec 64) : Unit → Program :=
  fun _ => routineImage (instructions os) base

theorem entry_replay (os) {base : BitVec 64} {s : State} (c : Initial base s)
    (code : (program os base ()).CodeLoaded s.mem) :
    LinkedExecution (program os base) s (decodedEvents prefixCode s) (tested s) := by
  have checked : checkStraightLine (routineImage (instructions os)) 0 prefixCode = true := by
    cases os <;> decide +kernel
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨_, path⟩ := fragment_replay checked pc code (decision c).live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted checked)

theorem rejected_replay (os) {base : BitVec 64} {s : State} (c : Initial base s)
    (code : (program os base ()).CodeLoaded s.mem) (bad : valid (inputValue s) = false) :
    LinkedExecution (program os base) s (decodedEvents prefixCode s ++ decodedEvents closing (tested s))
      (rejected s) ∧ Rejected s (rejected s) := by
  have checked : checkStraightLine (routineImage (instructions os)) 1448 closing = true := by
    cases os <;> decide +kernel
  obtain ⟨pc, result⟩ := rejected_returns c bad
  have beginning := entry_replay os c code
  obtain ⟨_, ending⟩ := fragment_replay checked pc (beginning.keeps_code code) result.live
  have suffix := replay_linked (imageAt := program os base) (routine := ()) ending (checkStraightLine_permitted checked)
  rw [ending.decoded_events] at suffix
  exact ⟨beginning.append suffix, result⟩

end Crypto.Secp256k1.Sign.ARM64
