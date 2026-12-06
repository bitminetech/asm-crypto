import Proofs.AES128GCMAE.ARMGeometry
import Proofs.AES128GHASH.ARM64.Serial

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation ModeledCPUABI)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)

abbrev Hash := AES128GHASH.ARM64.SerialInvocation

inductive HashSite
  | associated | ciphertext | lengths

def HashSite.call : HashSite → CallSite
  | .associated => .associated
  | .ciphertext => .authenticatedCiphertext
  | .lengths => .lengths

structure HashWindow {base : Addr} (call : Invocation base) (s : State) : Prop where
  pc : ∃ site : HashSite, s.pc = base + BitVec.ofNat 64 site.call.offset
  current : s.status = .Running
  stack : s.sp = workspaceBase call.cpu
  state : s.readReg64 .x0 = workspaceBase call.cpu + 768#64
  key : s.readReg64 .x1 = workspaceBase call.cpu + 704#64
  input : Readable s.mem (AES128GHASH.ARM64.inputRegion s)
  separate : (stackRegion (workspaceBase call.cpu) 16).Disjoint (AES128GHASH.ARM64.inputRegion s)

private theorem child_link_aligned (p : Addr) (aligned : p.toNat % 4 = 0) : (p + 4#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
  change (p.toNat + 4) % 4 = 0
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem linked_hash {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (window : HashWindow call s) :
    ∃ (site : HashSite) (hash : Hash (hashBase base)) (obs : List InstructionObservation) (out : State),
      hash.cpu = execute site.call.operation s ∧
      s.pc = base + BitVec.ofNat 64 site.call.offset ∧
      LinkedExecution (imageAt base) s obs out ∧
      out.pc = s.pc + 4#64 ∧ out.sp = workspaceBase call.cpu ∧ out.status = .Running ∧
      obs.length ≤ 1 + AES128GHASH.ARM64.budget (AES128GHASH.ARM64.count s).toNat ∧
      AES128GHASH.ARM64.SerialResult hash out ∧
      ∃ bodyObs, obs = instructionObservation site.call.operation s :: bodyObs ∧
        Replay (imageAt base .hash) hash.cpu (AES128GHASH.ARM64.ghashPath (AES128GHASH.ARM64.count hash.cpu).toNat) bodyObs out := by
  obtain ⟨site, atCall⟩ := window.pc
  let entry := execute site.call.operation s
  have jump := site.call.native atCall (call.images.kept start) window.current
  have prefixRun := start.append jump
  obtain ⟨target, link, sameMem, sameSP, status⟩ := site.call.target_state atCall
  have exactTarget : entry.pc = hashBase base := by
    rw [target]
    cases site <;> rfl
  have stack : entry.sp = workspaceBase call.cpu := sameSP.trans window.stack
  have state : entry.readReg64 .x0 = workspaceBase call.cpu + 768#64 := by cases site <;> exact window.state
  have key : entry.readReg64 .x1 = workspaceBase call.cpu + 704#64 := by cases site <;> exact window.key
  have input : AES128GHASH.ARM64.inputRegion entry = AES128GHASH.ARM64.inputRegion s := by cases site <;> rfl
  have room : 16 ≤ entry.sp.toNat := by rw [stack]; have := workspace_room call; omega
  have stateArea : AES128GHASH.ARM64.yRegion entry = ⟨workspaceBase call.cpu + BitVec.ofNat 64 768, 16⟩ := by
    unfold AES128GHASH.ARM64.yRegion
    rw [state]
  have keyArea : AES128GHASH.ARM64.hRegion entry = ⟨workspaceBase call.cpu + BitVec.ofNat 64 704, 16⟩ := by
    unfold AES128GHASH.ARM64.hRegion
    rw [key]
  have scratch : AES128GHASH.ARM64.scratchRegion entry = stackRegion (workspaceBase call.cpu) 16 := by
    unfold AES128GHASH.ARM64.scratchRegion stackRegion
    rw [stack]
  have yInside (p : Addr) (hit : (AES128GHASH.ARM64.yRegion entry).Contains p) :=
    slot_inside call 768 16 (by decide) p (stateArea ▸ hit)
  have hInside (p : Addr) (hit : (AES128GHASH.ARM64.hRegion entry).Contains p) :=
    slot_inside call 704 16 (by decide) p (keyArea ▸ hit)
  have scratchInside (p : Addr) (hit : (AES128GHASH.ARM64.scratchRegion entry).Contains p) :=
    child_inside call 16 (by decide) p (scratch ▸ hit)
  have baseAligned : base.toNat % 4 = 0 := (Crypto.ARM64.Imported.codeLoaded_iff.mp call.images.wrapper).1
  have pcAligned : s.pc.toNat % 4 = 0 := by
    rw [atCall, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod]
    rw [baseAligned]
    cases site <;> rfl
  have active : entry.status = .Running := status.trans window.current
  let hash : Hash (hashBase base) := by
    refine ⟨entry, exactTarget, active, (call.images.kept prefixRun).hash, room, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact workspace_aligned call
    · rw [link]; exact child_link_aligned _ pcAligned
    · rw [stateArea]
      change (workspaceBase call.cpu + BitVec.ofNat 64 768).toNat % 8 = 0
      have := slot_alignment call 768 (by decide) (by decide)
      omega
    · rw [keyArea]
      change (workspaceBase call.cpu + BitVec.ofNat 64 704).toNat % 8 = 0
      have := slot_alignment call 704 (by decide) (by decide)
      omega
    · rw [stateArea]; exact slot_valid call 768 16 (by decide)
    · rw [keyArea]; exact slot_valid call 704 16 (by decide)
    · rw [input]; exact window.input.valid
    · exact stackRegion_valid _ _ room
    · rw [stateArea, scratch]
      intro p hit
      exact child_slot_disjoint call 16 768 16 (by decide) (by decide) p ⟨hit.2, hit.1⟩
    · rw [scratch, input]; exact window.separate
    · intro p hit; exact read_of_run call prefixRun (call.stackAccess.bytes p (yInside p hit))
    · intro p hit; exact write_of_run call prefixRun (call.stackAccess.writes p (yInside p hit))
    · intro p hit; exact read_of_run call prefixRun (call.stackAccess.bytes p (hInside p hit))
    · intro p hit; rw [sameMem]; exact window.input.bytes p (input ▸ hit)
    · intro p hit; exact read_of_run call prefixRun (call.stackAccess.bytes p (scratchInside p hit))
    · intro p hit; exact write_of_run call prefixRun (call.stackAccess.writes p (scratchInside p hit))
  obtain ⟨observed, out, replay, allowed, bounded, done⟩ := hash.serial
  have childRun : LinkedExecution (imageAt base) entry observed out :=
    replay_linked (imageAt := imageAt base) (routine := .hash) replay allowed
  have count : AES128GHASH.ARM64.count entry = AES128GHASH.ARM64.count s := by cases site <;> rfl
  refine ⟨site, hash, _, out, rfl, atCall, jump.append childRun, done.returns.trans link,
    done.abi.stack.trans stack, done.running, ?_, done, observed, rfl, replay⟩
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  exact Nat.add_le_add_left (by simpa only [count] using bounded) _

end Crypto.AES128GCMAE.ARM64
