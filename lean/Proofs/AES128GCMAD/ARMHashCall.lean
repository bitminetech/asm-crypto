import Proofs.AES128GCMAD.ARMWorkRegions
import Proofs.AES128GHASH.ARM64.Serial

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.AES128GCMAE.ARM64 (Addr Readable workspaceBase)

inductive HashSite
  | associated | ciphertext | lengths

def HashSite.call : HashSite → CallSite
  | .associated => .associated
  | .ciphertext => .ciphertext
  | .lengths => .lengths

structure HashWindow {base : Addr} (call : Invocation base) (site : HashSite) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 site.call.offset
  current : s.status = .Running
  stack : s.sp = workspaceBase call.cpu
  state : s.readReg64 .x0 = workspaceBase call.cpu + 768#64
  key : s.readReg64 .x1 = workspaceBase call.cpu + 704#64
  input : Readable s.mem (AES128GHASH.ARM64.inputRegion s)
  separate : (stackRegion (workspaceBase call.cpu) 16).Disjoint (AES128GHASH.ARM64.inputRegion s)

private theorem aligned_add {p off : Addr} {n : Nat} (fits : n ∣ 2 ^ 64)
    (baseAligned : p.toNat % n = 0) (offsetAligned : off.toNat % n = 0) : (p + off).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ fits, Nat.add_mod, baseAligned, offsetAligned, Nat.zero_add, Nat.zero_mod]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem linked_hash {base : Addr} (call : Invocation base) (site : HashSite) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (window : HashWindow call site s) :
    ∃ (hash : AES128GHASH.ARM64.SerialInvocation (hashBase base)) (obs : List InstructionObservation) (out : State),
      hash.cpu = execute site.call.operation s ∧ LinkedExecution (imageAt base) s obs out ∧
      out.pc = s.pc + 4#64 ∧ out.sp = workspaceBase call.cpu ∧ out.status = .Running ∧
      obs.length ≤ 1 + AES128GHASH.ARM64.budget (AES128GHASH.ARM64.count s).toNat ∧
      AES128GHASH.ARM64.SerialResult hash out ∧
      ∃ bodyObs, obs = instructionObservation site.call.operation s :: bodyObs ∧
        Replay (imageAt base .hash) hash.cpu (AES128GHASH.ARM64.ghashPath (AES128GHASH.ARM64.count hash.cpu).toNat) bodyObs out := by
  let entry := execute site.call.operation s
  have jump := site.call.native window.pc (call.images.kept start) window.current
  have prefixRun := start.append jump
  obtain ⟨target, link, sameMem, sameSP, status⟩ := site.call.target_state window.pc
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
    rw [window.pc]
    apply aligned_add (by decide) baseAligned
    cases site <;> rfl
  have workEven : (workspaceBase call.cpu).toNat % 8 = 0 := by have := workspace_aligned call; omega
  let hash : AES128GHASH.ARM64.SerialInvocation (hashBase base) := by
    refine ⟨entry, exactTarget, status.trans window.current, (call.images.kept prefixRun).hash, room, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact workspace_aligned call
    · rw [link]; exact aligned_add (by decide) pcAligned (by decide)
    · rw [stateArea]; exact aligned_add (by decide) workEven (by decide)
    · rw [keyArea]; exact aligned_add (by decide) workEven (by decide)
    · rw [stateArea]; exact slot_valid call 768 16 (by decide)
    · rw [keyArea]; exact slot_valid call 704 16 (by decide)
    · rw [input]; exact window.input.valid
    · exact stackRegion_valid _ _ room
    · rw [stateArea, scratch]
      intro p hit
      exact child_slot_disjoint call 16 768 16 (by decide) (by decide) p ⟨hit.2, hit.1⟩
    · rw [scratch, input]; exact window.separate
    · intro p hit; exact read_of_run prefixRun (call.stackAccess.bytes p (yInside p hit))
    · intro p hit; exact write_of_run prefixRun (call.stackAccess.writes p (yInside p hit))
    · intro p hit; exact read_of_run prefixRun (call.stackAccess.bytes p (hInside p hit))
    · intro p hit; rw [sameMem]; exact window.input.bytes p (input ▸ hit)
    · intro p hit; exact read_of_run prefixRun (call.stackAccess.bytes p (scratchInside p hit))
    · intro p hit; exact write_of_run prefixRun (call.stackAccess.writes p (scratchInside p hit))
  obtain ⟨observed, out, replay, allowed, bounded, done⟩ := hash.serial
  have child := replay_linked (imageAt := imageAt base) (routine := .hash) replay allowed
  have count : AES128GHASH.ARM64.count entry = AES128GHASH.ARM64.count s := by cases site <;> rfl
  refine ⟨hash, _, out, rfl, jump.append child, done.returns.trans link, done.abi.stack.trans stack,
    done.running, ?_, done, observed, rfl, replay⟩
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  exact Nat.add_le_add_left (by simpa only [count] using bounded) _

end Crypto.AES128GCMAD.ARM64
