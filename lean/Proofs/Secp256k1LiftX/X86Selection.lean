import Proofs.Secp256k1LiftX.X86Route

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)

theorem Invocation.test_parity {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u (throughRoot (keyX s)))
    (site : u.rip = base + 331#64) :
    ∃ t events, LinkedReplay (family base) a u events t ∧ Recorded base a s (parityActions (matchesTag s)) events ∧
      Engine base s t (throughParity (keyX s)) ∧
      t.rip = base + BitVec.ofNat 64 (afterParity (matchesTag s)) := by
  obtain ⟨r1,e1,p1⟩ := c.init_path path e true site
  have h1 := ActionEvents.block (a := a) (.init true) (argumentOffset 6) e.regs site e1.regs p1
  have path1 := path.append r1
  obtain ⟨v,events,r2,h2,e2,p2⟩ := c.run_call 6 path1 e1 p1
  have path2 := path1.append r2
  obtain ⟨r3,e3,p3⟩ := c.copy_path path2 e2 true (by intro; rfl) p2
  have h3 := ActionEvents.block (a := a) (.copy true) 441 e2.regs p2 e3.regs p3
  obtain ⟨r4,e4,p4⟩ := c.parity_path (path2.append r3) e3 p3
  have next : (execute parityCode (execute (copyCode true) v)).rip =
      base + BitVec.ofNat 64 (afterParity (matchesTag s)) := by
    rw [p4]; cases matchesTag s <;> rfl
  have h4 := ActionEvents.block (a := a) .parity (afterParity (matchesTag s)) e3.regs p3 e4.regs next
  exact ⟨_,_,r1.append (r2.append (r3.append r4)),.cons h1 (.cons (act := .call 6) h2 (.cons h3 (.single h4))),e4,next⟩

def selectedSlots (x : Nat) (keepY : Bool) := if keepY then throughParity x else afterCall x 7

theorem Invocation.select_y {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace} (keepY : Bool)
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u (throughParity (keyX s)))
    (site : u.rip = base + BitVec.ofNat 64 (afterParity keepY)) :
    ∃ t events, LinkedReplay (family base) a u events t ∧ Recorded base a s (if keepY then [] else negateActions) events ∧
      Engine base s t (selectedSlots (keyX s) keepY) ∧ t.rip = base + 526#64 := by
  cases keepY
  · obtain ⟨r1,e1,p1⟩ := c.init_path path e false site
    have h1 := ActionEvents.block (a := a) (.init false) (argumentOffset 7) e.regs site e1.regs p1
    obtain ⟨v,events,r2,h2,e2,p2⟩ := c.run_call 7 (path.append r1) e1 p1
    exact ⟨_,_,r1.append r2,.cons h1 (.single (act := .call 7) h2),e2,p2⟩
  · exact ⟨u,[],.nil _,.nil,e,site⟩

end Crypto.Secp256k1.LiftX.X86_64
