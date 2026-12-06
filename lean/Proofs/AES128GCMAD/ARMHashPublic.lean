import Proofs.AES128GCMAD.ARMHashSetup
import Proofs.AES128GHASH.ARM64.Equal

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase workspace_address inputBuffer aadBuffer hashCiphertextEvents hashLengthEvents)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay branchEvent)
open AES128GHASH.ARM64 (count ghashPath SameBlockPublic ghash_replay_trace path_before_return)

structure HashTrace (base : Addr) (site : HashSite) (s : State) (events : List InstructionObservation) (out : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 site.call.offset
  body : ∃ body, events = instructionObservation site.call.operation s :: body ∧
    Replay (imageAt base .hash) (execute site.call.operation s) (ghashPath (count s).toNat) body out

structure HashCallPublic (s t : State) : Prop where
  stack : s.sp = t.sp
  state : s.readReg64 .x0 = t.readReg64 .x0
  key : s.readReg64 .x1 = t.readReg64 .x1
  source : s.readReg64 .x2 = t.readReg64 .x2
  length : count s = count t

theorem HashTrace.same_observations {base : Addr} {site : HashSite} {s t out result : State} {left right : List InstructionObservation}
    (first : HashTrace base site s left out) (second : HashTrace base site t right result)
    (same : HashCallPublic s t) : left = right := by
  let leftEntry := execute site.call.operation s
  let rightEntry := execute site.call.operation t
  obtain ⟨a, traceA, runA⟩ := first.body
  obtain ⟨b, traceB, runB⟩ := second.body
  obtain ⟨pcA, linkA, _, stackA, _⟩ := site.call.target_state first.pc
  obtain ⟨pcB, linkB, _, stackB, _⟩ := site.call.target_state second.pc
  have target (v : Addr) : v = base + BitVec.ofNat 64 site.call.target → v = hashBase base := by
    intro value
    rw [value]
    cases site <;> rfl
  have pc := first.pc.trans second.pc.symm
  have link := linkA.trans ((congrArg (· + 4#64) pc).trans linkB.symm)
  have publicFlow : SameBlockPublic (hashBase base) leftEntry rightEntry := by
    apply SameBlockPublic.entry (target _ pcA) (target _ pcB) (stackA.trans (same.stack.trans stackB.symm))
    · cases site <;> exact same.state
    · cases site <;> exact same.key
    · cases site <;> exact same.source
    · cases site <;> exact same.length
    · exact link
  have path : ghashPath (count t).toNat = ghashPath (count s).toNat := by rw [same.length]
  rw [path] at runB
  have body := ghash_replay_trace runA runB publicFlow (path_before_return _)
  rw [traceA, traceB, body]
  congr 1
  change branchEvent s.pc s.sp leftEntry.pc = branchEvent t.pc t.sp rightEntry.pc
  rw [pc, same.stack, target _ pcA, target _ pcB]

def hashSource {base : Addr} (call : Invocation base) : HashSite → Addr
  | .associated => (aadPayload call).base
  | .ciphertext => (ciphertextPayload call).base
  | .lengths => workspaceBase call.cpu + 784#64

def hashSize {base : Addr} (call : Invocation base) : HashSite → Nat
  | .associated => call.associated.bytes.size
  | .ciphertext => call.sealed.bytes.size - 16
  | .lengths => 16

def hashSetupEvents {base : Addr} (call : Invocation base) : HashSite → List InstructionObservation
  | .associated => associatedSetupEvents (base + 0xb8#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x2) (call.cpu.readReg64 .x3)
  | .ciphertext => hashCiphertextEvents (base + 0xe0#64) (workspaceBase call.cpu)
  | .lengths => hashLengthEvents (base + 0xf4#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x3)

theorem workspace_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    workspaceBase a.cpu = workspaceBase b.cpu := by rw [workspace_address, workspace_address, same.stack]

structure HashPhaseTrace {base : Addr} (call : Invocation base) (site : HashSite) (events : List InstructionObservation) : Prop where
  body : ∃ s out body, events = hashSetupEvents call site ++ body ∧ HashTrace base site s body out ∧
    HashWindow call site s ∧ s.readReg64 .x2 = hashSource call site ∧ (count s).toNat = hashSize call site ∧
    body.length ≤ 1 + AES128GHASH.ARM64.budget (hashSize call site)

theorem HashPhaseTrace.bounded {base : Addr} {call : Invocation base} {site : HashSite} {events : List InstructionObservation}
    (trace : HashPhaseTrace call site events) : events.length ≤ 13 + AES128GHASH.ARM64.budget (hashSize call site) := by
  obtain ⟨_, _, _, observations, _, _, _, _, count⟩ := trace.body
  have setup : (hashSetupEvents call site).length ≤ 12 := by
    cases site
    · change 9 ≤ 12; decide +kernel
    · change 4 ≤ 12; decide +kernel
    · change 12 ≤ 12; decide +kernel
  rw [observations, List.length_append]
  omega

theorem HashPhaseTrace.same_observations {base : Addr} {a b : Invocation base} (same : SamePublic a b) {site : HashSite}
    {left right : List InstructionObservation} (first : HashPhaseTrace a site left) (second : HashPhaseTrace b site right) : left = right := by
  obtain ⟨_, _, x, observedA, hashA, stepA, argA, countA, _⟩ := first.body
  obtain ⟨_, _, y, observedB, hashB, stepB, argB, countB, _⟩ := second.body
  have stack := workspace_public same
  have source : hashSource a site = hashSource b site := by
    cases site <;> simp only [hashSource, aadPayload, ciphertextPayload, regionSlice, aadBuffer, inputBuffer,
      same.aadOffset, same.sealedOffset, stack, same.registers .x2 (by simp), same.registers .x3 (by simp)]
  have size : hashSize a site = hashSize b site := by cases site <;> simp only [hashSize, same.aadCount, same.sealedCount]
  have setup : hashSetupEvents a site = hashSetupEvents b site := by
    cases site <;> simp only [hashSetupEvents, stack, same.registers .x2 (by simp), same.registers .x3 (by simp)]
  have sameArgs : HashCallPublic _ _ := ⟨stepA.stack.trans (stack.trans stepB.stack.symm),
    stepA.state.trans ((congrArg (· + 768#64) stack).trans stepB.state.symm),
    stepA.key.trans ((congrArg (· + 704#64) stack).trans stepB.key.symm), argA.trans (source.trans argB.symm),
    BitVec.eq_of_toNat_eq (countA.trans (size.trans countB.symm))⟩
  rw [observedA, observedB, setup, hashA.same_observations hashB sameArgs]

end Crypto.AES128GCMAD.ARM64
