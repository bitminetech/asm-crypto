import Proofs.Secp256k1ECDH.ARMLoadResources
import Proofs.Secp256k1ECDH.ARMLoadResult

namespace Crypto.Secp256k1.ECDH.ARM64

open Arm64
open Crypto.ARM64.Imported (instructionObservation InstructionObservation projection_read64)
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def peerGate : Instr := .cbz .W64 true .x0 180#64

theorem peer_step (s : State) :
    execute peerGate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 180#64) := by
  by_cases h : s.readReg64 .x0 = 0#64
  · have read : s.readReg .W64 .x0 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [peerGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x0 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [peerGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]

theorem peer_pure : PureOperation peerGate where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [peer_step]; rfl
  projects := by intro s; rw [peer_step,peer_step,projection_read64]; cases s; rfl
  keepsPlatform := by intro s; rw [peer_step]; cases s; rfl

structure PeerFrame (s t : State) : Prop where
  stack : t.sp = s.sp - 384#64
  live : t.status = .Running
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p
  saves : ∀ p, (spills s).Contains p → t.mem.cells p = (framed s).mem.cells p

structure PeerResult (base : BitVec 64) (s t : State) : Prop extends PeerFrame s t where
  input : t.readReg64 .x19 = s.readReg64 .x1
  output : t.readReg64 .x20 = s.readReg64 .x2
  value : match basePoint (initialKey s) with
    | none => t.pc = base + 236#64 ∧ t.readReg64 .x0 = 5#64
    | some q => t.pc = base + 60#64 ∧
        PointAdd.ARM64.readPoint t (s.sp - 384#64 + 32#64) = PointAdd.ARM64.residues q

def peerEvents (s : State) (events : List InstructionObservation) (t : State) :=
  (startEvents s ++ events) ++ [instructionObservation peerGate t]

private theorem point_bridge {m : Arm64.Memory} {a : BitVec 64} {q : PointMul.Point}
    (p : Decompress.PointView m a q) :
    PointAdd.Point.mk (Crypto.P256.ModAdd.ARM64.readLimbs m a).value
      (Crypto.P256.ModAdd.ARM64.readLimbs m (a + 32#64)).value
      (Crypto.P256.ModAdd.ARM64.readLimbs m (a + 64#64)).value =
      PointAdd.ARM64.residues q := by
  rw [p.x,p.y,p.z]
  rfl

attribute [local irreducible] LiftX.lift initialKey

theorem peer_run {base : BitVec 64} {s t : State} (c : Initial base s)
    {events}
    (run : LinkedExecution (imagesAt base) (loadStart s) events t)
    (loaded : AfterLift base s t) :
    LinkedExecution (imagesAt base) s (peerEvents s events t) (execute peerGate t) ∧
    PeerResult base s (execute peerGate t) := by
  have e := load_started c
  have path := (start_replay c).append run
  have pc : t.pc = base + 56#64 := loaded.pc
  have live : (execute peerGate t).status = .Running := by rw [peer_step]; exact loaded.live
  refine ⟨path.append (site (off := 56) (op := peerGate) (by decide +kernel) pc (by decide)
    (path.keeps_code (c.loaded .main)) (.pure peer_pure) loaded.live live),?_⟩
  rw [peer_step]
  refine ⟨⟨loaded.stack,loaded.live,loaded.frame,loaded.spills⟩,loaded.input,loaded.output,?_⟩
  · have h := loaded.value
    unfold liftValue at h
    rw [projective_base] at h
    change decodedValue (basePoint (initialKey s)) _ _ _ at h
    cases hp : basePoint (initialKey s) with
    | none =>
      rw [hp] at h
      change t.readReg64 .x0 = 5#64 at h
      exact ⟨by simp [State.setPC,pc,h,BitVec.add_assoc],h⟩
    | some q =>
      rw [hp] at h
      simp only [decodedValue] at h
      exact ⟨by simp [State.setPC,pc,h.1,BitVec.add_assoc], by
        exact point_bridge h.2⟩

end Crypto.Secp256k1.ECDH.ARM64
