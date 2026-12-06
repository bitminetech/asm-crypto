import Proofs.AES128GCMAE.ARMHashCall
import Proofs.AES128GHASH.ARM64.Equal

namespace Crypto.AES128GCMAE.ARM64

open Arm64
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

theorem HashTrace.site_at {base : Addr} {site expected : HashSite} {s out : State} {obs : List InstructionObservation}
    (trace : HashTrace base site s obs out) (pc : s.pc = base + BitVec.ofNat 64 expected.call.offset) :
    site = expected := by
  have offset := congrArg (fun p => p - base) (trace.pc.symm.trans pc)
  have cancel (n : BitVec 64) : (base + n) - base = n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [cancel] at offset
  cases site <;> cases expected <;> first | rfl | contradiction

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

end Crypto.AES128GCMAE.ARM64
