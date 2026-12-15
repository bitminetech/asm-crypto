import Proofs.Secp256k1LiftX.ARMRoute

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)

theorem Invocation.test_parity {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u) (e : Engine base s u (throughRoot (keyX s)))
    (site : u.pc = base + 312#64) :
    ∃ t events, LinkedExecution (imageAt base) u events t ∧ Recorded base s (parityActions (matchesTag s)) events ∧
      Engine base s t (throughParity (keyX s)) ∧
      t.pc = base + BitVec.ofNat 64 (afterParity (matchesTag s)) := by
  obtain ⟨r1,e1,p1⟩ := c.init_path path e true site
  have h1 := ActionEvents.block (.init true) (argumentOffset 6) e.regs site e1.regs p1
  have path1 := path.append r1
  obtain ⟨v,events,r2,h2,e2,p2⟩ := c.run_call 6 path1 e1 p1
  have path2 := path1.append r2
  obtain ⟨r3,e3,p3⟩ := c.copy_path path2 e2 true (by intro; rfl) p2
  have h3 := ActionEvents.block (.copy true) 372 e2.regs p2 e3.regs p3
  obtain ⟨r4,e4,p4⟩ := c.parity_path (path2.append r3) e3 p3
  have next : (runDecoded parityCode (runDecoded (copyCode true) v)).pc =
      base + BitVec.ofNat 64 (afterParity (matchesTag s)) := by
    rw [p4]; cases matchesTag s <;> rfl
  have h4 := ActionEvents.block .parity (afterParity (matchesTag s)) e3.regs p3 e4.regs next
  exact ⟨_,_,r1.append (r2.append (r3.append r4)),.cons h1 (.cons (act := .call 6) h2 (.cons h3 (.single h4))),e4,next⟩

def selectedSlots (x : Nat) (keepY : Bool) := if keepY then throughParity x else afterCall x 7

theorem Invocation.select_y {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace} (keepY : Bool)
    (path : LinkedExecution (imageAt base) s trace u) (e : Engine base s u (throughParity (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (afterParity keepY)) :
    ∃ t events, LinkedExecution (imageAt base) u events t ∧ Recorded base s (if keepY then [] else negateActions) events ∧
      Engine base s t (selectedSlots (keyX s) keepY) ∧ t.pc = base + 416#64 := by
  cases keepY
  · obtain ⟨r1,e1,p1⟩ := c.init_path path e false site
    have h1 := ActionEvents.block (.init false) (argumentOffset 7) e.regs site e1.regs p1
    obtain ⟨v,events,r2,h2,e2,p2⟩ := c.run_call 7 (path.append r1) e1 p1
    exact ⟨_,_,r1.append r2,.cons h1 (.single (act := .call 7) h2),e2,p2⟩
  · exact ⟨u,[],.nil _ e.regs.live,.nil,e,site⟩

end Crypto.Secp256k1.LiftX.ARM64
