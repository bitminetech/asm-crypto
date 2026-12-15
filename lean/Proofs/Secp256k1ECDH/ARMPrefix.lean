import Proofs.Secp256k1ECDH.ARMPeer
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

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

attribute [local irreducible] LiftX.lift initialKey

structure PeerRejected (s t : State) : Prop where
  status : t.readReg64 .x0 = 5#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p
  live : t.status = .Running

theorem peer_rejected {base : BitVec 64} {s u : State} (c : Initial base s)
    {events} (run : LinkedExecution (imagesAt base) s events u) (before : PeerResult base s u)
    (bad : basePoint (initialKey s) = none) :
    LinkedExecution (imagesAt base) s (events ++ decodedEvents (callerLeave 288) u)
      (runDecoded (callerLeave 288) u) ∧ PeerRejected s (runDecoded (callerLeave 288) u) := by
  have status := before.value
  rw [bad] at status
  change u.pc = base + 236#64 ∧ u.readReg64 .x0 = 5#64 at status
  have rights := run_keeps_rights run
  have stack := before.stack
  have frameAt : u.sp + 288#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((u.sp + 288#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable (i : Fin 12) :
      u.mem.canRead (u.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt]
    apply rights.read
    have fits : 1216 + 8 * i.val + 8 ≤ (frame s).bytes := by
      change 1216 + 8 * i.val + 8 ≤ 1312
      have := i.isLt
      omega
    have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
    change s.mem.canRead ((frame s).base + 1216#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
    rw [show (frame s).base + 1216#64 = s.sp - 96#64 from spills_base s] at access
    exact access
  have serial : runDecoded (callerLeave 288) u = restoreState (releaseLocals u 288) 96#64 :=
    leave_caller _ _ aligned readable
  have atSaved (i : Fin 12) :
      u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have hold : ∀ p, (spills s).Contains p → u.mem.cells p = (framed s).mem.cells p :=
      before.saves
    have hv : (spills s).Valid := regionSlice_valid (frame s) 1216 96 c.frameRead.valid (by change 1312 ≤ 1312; decide)
    have eq := Crypto.P256.PointLoad.read_word_on hv hold (8 * i.val)
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
    rw [spills_base, (framed_effect c).memory, frameMem] at eq
    exact eq.trans (writeWords_word _ _ _ _ _ i.isLt (by decide))
  have live : (runDecoded (callerLeave 288) u).status = .Running := by rw [serial]; exact before.live
  have leaf := fragment (off := 236) (code := callerLeave 288) (by decide +kernel) status.1
    (run.keeps_code (c.loaded .main)) live
  refine ⟨run.append leaf,⟨?_,?_,?_,?_,?_,live⟩⟩
  · rw [serial, keeps_status]
    exact status.2
  · rw [serial]
    change u.mem.read64 (u.sp + 288#64 + 8#64) = _
    rw [frameAt]
    exact atSaved ⟨1, by decide⟩
  · rw [serial]
    change u.sp + 288#64 + 96#64 = s.sp
    rw [frameAt]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [serial, restored_register]
    change u.mem.read64 (u.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [frameAt]
    exact atSaved i
  · intro p away
    rw [serial]
    change u.mem.cells p = s.mem.cells p
    exact before.outside p away

private theorem original_key {base : BitVec 64} {s : State} (c : Initial base s)
    {u : State} (ready : PeerResult base s u) :
    digestValue (digestAt u.mem (s.readReg64 .x1)) = inputValue s := by
  unfold inputValue digestValue digestAt
  change EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets u.mem (s.readReg64 .x1) 32) =
    EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets s.mem (s.readReg64 .x1) 32)
  apply congrArg EthLib.Base.ByteOrder.ofBE
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i hi
  have h := Crypto.ARM64.Imported.caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
  have held := ready.outside _ (fun hit => c.frameInput _ ⟨hit, h⟩)
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)


structure KeyStage (s t : State) : Prop where
  pc : t.pc = s.pc + 24#64
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  value : (limbs t).value = digestValue (digestAt s.mem (s.readReg64 .x19))

theorem load_stage (s : State) (reads : Reads s.mem (s.readReg64 .x19)) :
    KeyStage s (runDecoded loadKey s) := by
  have parsed := loaded_key_value s reads
  have same := load_key s reads
  rw [same]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [keyLoaded, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · simp (config := {decide := true}) [keyLoaded, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · exact (congrArg (fun q => (limbs q).value) same).symm.trans parsed

theorem peer_reads {base : BitVec 64} {s u : State} (c : Initial base s)
    {events} (run : LinkedExecution (imagesAt base) s events u) (before : PeerResult base s u) :
    Reads u.mem (u.readReg64 .x19) := by
  intro i
  rw [before.input]
  apply (run_keeps_rights run).read
  exact caller_region_read _ _ c.inputRead.valid c.inputRead.read _ _ (by
    change 8 * i.val + 8 ≤ 32
    have := i.isLt
    omega)

def completePrefix (s u : State) (events : List InstructionObservation) (q : PointMul.Point) : Prefix s :=
  ⟨runDecoded loadKey u, events ++ decodedEvents loadKey u, q⟩

theorem peer_accepted {base : BitVec 64} {s u : State} (c : Initial base s)
    {events} (run : LinkedExecution (imagesAt base) s events u) (before : PeerResult base s u)
    (bound : events.length ≤ LiftX.ARM64.stepBound + 26) {q : PointMul.Point} (ok : basePoint (initialKey s) = some q) :
    @Entry base s (completePrefix s u events q) := by
  have h := before.value
  rw [ok] at h
  dsimp only at h
  have k := load_stage u (peer_reads c run before)
  have live := k.live.trans before.live
  have leaf := fragment (off := 60) (code := loadKey) (by decide +kernel) h.1
    (run.keeps_code (c.loaded .main)) live
  have path := run.append leaf
  have rights := run_keeps_rights path
  have state : Entered base s (runDecoded loadKey u) := by
    refine ⟨?_,k.input.trans before.input,k.output.trans before.output,k.stack.trans before.stack,
      live,?_,rights.read,rights.write,?_,?_⟩
    · rw [k.pc,h.1,BitVec.add_assoc]
      rfl
    · rw [k.value,before.input]
      exact original_key c before
    · rw [k.memory]; exact before.outside
    · rw [k.memory]; exact before.saves
  letI : Prefix s := completePrefix s u events q
  refine ⟨c,path,state,?_,ok,?_⟩
  · change (events ++ decodedEvents loadKey u).length ≤ LiftX.ARM64.stepBound + 32
    rw [List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length]
    exact Nat.add_le_add_right bound 6
  · change PointAdd.ARM64.readPoint (runDecoded loadKey u) _ = _
    unfold PointAdd.ARM64.readPoint
    rw [k.memory]
    exact h.2

end Crypto.Secp256k1.ECDH.ARM64
