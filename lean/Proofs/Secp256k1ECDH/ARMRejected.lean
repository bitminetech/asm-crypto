import Proofs.Secp256k1ECDH.ARMEntry
import Proofs.Secp256k1PointMul.ARMReturn

namespace Crypto.Secp256k1.ECDH.ARM64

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

def tested (s : State) [Prefix s] := runDecoded gate (entered s)
def rejected (s : State) [Prefix s] := runDecoded (callerLeave 288) (tested s)

attribute [local irreducible] runDecoded

theorem gate_order_grants {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    Crypto.BlsSecretKey.ARM64.Reads (entered s).mem (orderAt (entered s)) := by
  have before := enter_native c
  have address : orderAt (entered s) = (constants base).base + 104#64 := by
    unfold orderAt
    rw [before.pc]
    simp only [constants, BitVec.add_assoc]
    rfl
  intro i
  rw [address]
  apply before.read
  have fits : 104 + 8 * i.val + 8 ≤ (constants base).bytes := by
    change 104 + 8 * i.val + 8 ≤ 400
    have := i.isLt
    omega
  have allowed := caller_region_read _ _ c.table.valid c.table.read _ _ fits
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at allowed
  exact allowed

theorem native_gate {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    Tested (entered s) (tested s) := by
  have before := enter_native c
  have address : orderAt (entered s) = (constants base).base + 104#64 := by
    unfold orderAt
    rw [before.pc]
    simp only [constants, BitVec.add_assoc]
    rfl
  have same p (inside : (constants base).Contains p) : (entered s).mem.cells p = s.mem.cells p :=
    before.outside p (fun near => c.frameTable p ⟨near, inside⟩)
  have literal : readLimbs (entered s).mem (orderAt (entered s)) = orderWords := by
    rw [address]
    exact (read_limbs_on c.table.valid same 104 (by change 136 ≤ 400; decide)).trans c.orderLiteral
  exact test_scalar (entered s) (gate_order_grants c) literal

theorem gate_replay {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    LinkedExecution (imagesAt base) (entered s) (decodedEvents gate (entered s)) (tested s) := by
  have checked : checkStraightLine (Crypto.Poly1305.ARM64.routineImage ECDHImage.ARM64.instructions) 84 gate = true := by
    decide +kernel
  have before := enter_native c
  have good : (runDecoded gate (entered s)).status = .Running := (native_gate c).live.trans before.live
  obtain ⟨_, path⟩ := fragment_replay checked before.pc ((entry_replay c).keeps_code (c.loaded .main)) good
  rw [← path.decoded_events]
  exact replay_linked (imageAt := imagesAt base) (routine := .main) path (checkStraightLine_permitted checked)

structure Rejected (s t : State) : Prop where
  status : t.readReg64 .x0 = 4#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p
  live : t.status = .Running

theorem keeps_status (s : State) :
    (restoreState s 96#64).readReg64 .x0 = s.readReg64 .x0 := by
  simp (config := {decide := true}) [restoreState, restoreRegs, State.readReg64, State.writeReg64,
    State.writeReg, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x21,
    Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28, Reg.x29, Reg.lr]

theorem rejected_returns {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s)
    (bad : valid (inputValue s) = false) :
    (tested s).pc = base + 236#64 ∧ Rejected s (rejected s) := by
  have before := enter_native c
  have gate := native_gate c
  have stack : (tested s).sp = s.sp - 384#64 := gate.stack.trans before.stack
  have frameAt : (tested s).sp + 288#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : (((tested s).sp + 288#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable (i : Fin 12) :
      (tested s).mem.canRead ((tested s).sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt, gate.memory]
    apply before.read
    have fits : 1216 + 8 * i.val + 8 ≤ (frame s).bytes := by
      change 1216 + 8 * i.val + 8 ≤ 1312
      have := i.isLt
      omega
    have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
    change s.mem.canRead ((frame s).base + 1216#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
    rw [show (frame s).base + 1216#64 = s.sp - 96#64 from spills_base s] at access
    exact access
  have serial : rejected s = restoreState (releaseLocals (tested s) 288) 96#64 :=
    leave_caller _ _ aligned readable
  have atSaved (i : Fin 12) :
      (tested s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [gate.memory]
    have hold : ∀ p, (spills s).Contains p → (entered s).mem.cells p = (framed s).mem.cells p :=
      before.saves
    have hv : (spills s).Valid := regionSlice_valid (frame s) 1216 96 c.frameRead.valid (by change 1312 ≤ 1312; decide)
    have eq := Crypto.P256.PointLoad.read_word_on hv hold (8 * i.val)
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
    rw [spills_base, (framed_effect c.toInitial).memory, frameMem] at eq
    exact eq.trans (writeWords_word _ _ _ _ _ i.isLt (by decide))
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [gate.pc, before.value, bad, before.pc, BitVec.add_assoc]
    rfl
  · rw [serial, keeps_status]
    exact gate.status
  · rw [serial]
    change (tested s).mem.read64 ((tested s).sp + 288#64 + 8#64) = _
    rw [frameAt]
    exact atSaved ⟨1, by decide⟩
  · rw [serial]
    change (tested s).sp + 288#64 + 96#64 = s.sp
    rw [frameAt]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [serial, restored_register]
    change (tested s).mem.read64 ((tested s).sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [frameAt]
    exact atSaved i
  · intro p away
    rw [serial]
    change (tested s).mem.cells p = s.mem.cells p
    rw [gate.memory]
    exact before.outside p away
  · rw [serial]
    exact gate.live.trans before.live

theorem rejected_replay {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s)
    (bad : valid (inputValue s) = false) :
    LinkedExecution (imagesAt base) s
      ((prefixEvents s ++ decodedEvents gate (entered s)) ++ decodedEvents (callerLeave 288) (tested s))
      (rejected s) ∧ Rejected s (rejected s) := by
  have checked : checkStraightLine (Crypto.Poly1305.ARM64.routineImage ECDHImage.ARM64.instructions) 236
      (callerLeave 288) = true := by decide +kernel
  obtain ⟨pc, result⟩ := rejected_returns c bad
  have beginning := (entry_replay c).append (gate_replay c)
  obtain ⟨_, ending⟩ := fragment_replay checked pc (beginning.keeps_code (c.loaded .main)) result.live
  have suffix := replay_linked (imageAt := imagesAt base) (routine := .main) ending (checkStraightLine_permitted checked)
  rw [ending.decoded_events] at suffix
  exact ⟨beginning.append suffix, result⟩

end Crypto.Secp256k1.ECDH.ARM64
