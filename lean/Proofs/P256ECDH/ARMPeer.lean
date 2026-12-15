import Proofs.P256ECDH.ARMLoadResources
import Proofs.P256ECDH.ARMLoadResult

namespace Crypto.P256.ECDH.ARM64

open Arm64
open Crypto.ARM64.Imported (instructionObservation InstructionObservation projection_read64)
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.P256.PointLoad.ARM64 (initialKey outputAt stackAt)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def peerGate : Instr := .cbz .W64 true .x0 160#64

theorem peer_step (s : State) :
    execute peerGate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 160#64) := by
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
    | none => t.pc = base + 216#64 ∧ t.readReg64 .x0 = 5#64
    | some q => t.pc = base + 60#64 ∧
        PointAdd.ARM64.readPoint t (s.sp - 384#64 + 32#64) = PointAdd.ARM64.residues q

def peerEvents (s : State) (events : List InstructionObservation) (t : State) :=
  (startEvents s ++ events) ++ [instructionObservation peerGate t]

theorem peer_run {base : BitVec 64} {s t : State} (c : Initial base s)
    {events}
    (run : LinkedExecution (imagesAt base) (loadStart s) events t)
    (loaded : LoadedPeer (loadBase base) (loadStart s) t) :
    LinkedExecution (imagesAt base) s (peerEvents s events t) (execute peerGate t) ∧
    PeerResult base s (execute peerGate t) := by
  have e := load_started c
  have path := (start_replay c).append run
  have pc : t.pc = base + 56#64 := loaded.restored.pc.trans e.link
  have live : (execute peerGate t).status = .Running := by rw [peer_step]; exact loaded.live
  refine ⟨path.append (site (off := 56) (op := peerGate) (by decide +kernel) pc (by decide)
    (path.keeps_code (c.loaded .main)) (.pure peer_pure) loaded.live live),?_⟩
  have st : t.sp = s.sp - 384#64 := loaded.restored.stack.trans e.stack
  have reg19 : t.readReg64 .x19 = s.readReg64 .x1 :=
    (loaded.restored.registers 2).trans e.input
  have reg20 : t.readReg64 .x20 = s.readReg64 .x2 :=
    (loaded.restored.registers 3).trans e.output
  have outside := loaded.frame
  change ∀ p, ¬((stackAt (loadStart s)).Contains p ∨ (outputAt (loadStart s)).Contains p) →
    t.mem.cells p = (loadStart s).mem.cells p at outside
  obtain ⟨fr,dst,_,_⟩ := load_regions c
  rw [fr,dst,e.memory] at outside
  have fit1 : 704 + 224 ≤ (frame s).bytes := by change 928 ≤ 1312; decide
  have fit2 : 960 + 96 ≤ (frame s).bytes := by change 1056 ≤ 1312; decide
  have fit3 : 1216 + 96 ≤ (frame s).bytes := by change 1312 ≤ 1312; decide
  rw [peer_step] at live ⊢
  refine ⟨⟨st,live,?_,?_⟩,reg19,reg20,?_⟩
  · intro p away
    exact (outside p (fun h => away (h.elim (regionSlice_inside _ _ _ c.frameRead.valid fit1 p)
      (regionSlice_inside _ _ _ c.frameRead.valid fit2 p)))).trans (framed_outside c p away)
  · intro p saved
    apply outside
    intro h
    rcases h with h|h
    · exact regionSlices_disjoint _ 704 224 _ _ c.frameRead.valid (by decide) fit3 p ⟨h,saved⟩
    · exact regionSlices_disjoint _ 960 96 _ _ c.frameRead.valid (by decide) fit3 p ⟨h,saved⟩
  · have h := loaded.value
    change (match basePoint (initialKey (loadStart s)) with
      | none => t.readReg64 .x0 = 5#64
      | some q => t.readReg64 .x0 = 0#64 ∧
          PointAdd.ARM64.readPoint t (outputAt (loadStart s)).base = PointAdd.ARM64.residues q) at h
    rw [load_key_same c] at h
    cases hp : basePoint (initialKey s) with
    | none =>
      rw [hp] at h
      change t.readReg64 .x0 = 5#64 at h
      exact ⟨by simp [State.setPC,pc,h,BitVec.add_assoc],h⟩
    | some q =>
      rw [hp] at h
      dsimp only at h
      exact ⟨by simp [State.setPC,pc,h.1,BitVec.add_assoc], by
        have hh := h.2
        unfold outputAt at hh
        simp only [e.target] at hh
        exact hh⟩

end Crypto.P256.ECDH.ARM64
