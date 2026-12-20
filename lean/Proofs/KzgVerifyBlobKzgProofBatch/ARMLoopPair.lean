import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopAccess
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.ARM64.Linked (LinkedExecution)



structure Guard (l : Loop) (p : Placement) (base : BitVec 64) (i n : Nat)
    (s : State) : Prop where
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (armSite l).offset
  row : (s.readReg64 .x26).toNat = i
  count : (s.readReg64 .x25).toNat = n
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

section
variable {l : Loop} {p : Placement} {base : BitVec 64} {i n : Nat} {s t : State}

theorem Guard.run (h : Guard l p base i n s) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents (test l) s) (runDecoded (test l) s) :=
  placed_test l base s h.profile h.pc h.code h.live

theorem Guard.pair (h : Guard l p base i n s) (g : Guard l p base i n t)
    (stack : s.sp = t.sp) :
    ∃ es, LinkedExecution (fun _ : Unit => Calls.program p base) s es (runDecoded (test l) s) ∧
      LinkedExecution (fun _ : Unit => Calls.program p base) t es (runDecoded (test l) t) := by
  have traces := same_trace l s t (h.pc.trans g.pc.symm) stack
    (BitVec.eq_of_toNat_eq (h.row.trans g.row.symm)) (BitVec.eq_of_toNat_eq (h.count.trans g.count.symm))
  have right := g.run
  rw [← traces.1] at right
  exact ⟨_,h.run,right⟩

theorem Guard.state (h : Guard l p base i n s) :
    let t := runDecoded (test l) s
    t.pc = (if i < n then base + BitVec.ofNat 64 (armSite l).offset + 8#64
      else base + BitVec.ofNat 64 (armSite l).stop) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26 :=
  guard_state l h.pc h.row h.count

#print axioms Guard.run
#print axioms Guard.pair
#print axioms Guard.state
end

structure Back (l : Loop) (p : Placement) (base : BitVec 64) (i n : Nat)
    (s : State) : Prop where
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (armSite l).backOffset
  row : (s.readReg64 .x26).toNat = i
  count : (s.readReg64 .x25).toNat = n
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

section
variable {l : Loop} {p : Placement} {base : BitVec 64} {i n : Nat} {s t : State}

theorem Back.run (h : Back l p base i n s) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents (back l) s) (runDecoded (back l) s) :=
  placed_back l base s h.profile h.pc h.code h.live

theorem Back.pair (h : Back l p base i n s) (g : Back l p base i n t)
    (stack : s.sp = t.sp) :
    ∃ es, LinkedExecution (fun _ : Unit => Calls.program p base) s es (runDecoded (back l) s) ∧
      LinkedExecution (fun _ : Unit => Calls.program p base) t es (runDecoded (back l) t) := by
  have traces := same_trace l s t (h.pc.trans g.pc.symm) stack
    (BitVec.eq_of_toNat_eq (h.row.trans g.row.symm)) (BitVec.eq_of_toNat_eq (h.count.trans g.count.symm))
  have right := g.run
  rw [← traces.2] at right
  exact ⟨_,h.run,right⟩

theorem Back.state (h : Back l p base i n s) (lt : i < n) :
    let t := runDecoded (back l) s
    t.pc = base + BitVec.ofNat 64 (armSite l).offset ∧ t.sp = s.sp ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧ (t.readReg64 .x26).toNat = i+1 :=
  back_state l h.pc h.row h.count lt

theorem Back.frame (h : Back l p base i n s) (r : Crypto.Baseline.Region) :
    let t := runDecoded (back l) s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents (back l) s) (runDecoded (back l) s) ∧
    ∀ q, r.Contains q → t.mem.cells q = s.mem.cells q := by
  refine ⟨h.run,?_⟩
  intro q hit
  rw [advance]
  rfl

#print axioms Back.frame
#print axioms Back.run
#print axioms Back.pair
#print axioms Back.state
end
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
