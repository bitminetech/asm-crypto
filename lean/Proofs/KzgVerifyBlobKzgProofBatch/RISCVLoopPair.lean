import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopAccess
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (Region)

structure Guard (l : Loop) (p : Placement) (base : BitVec 64) (i n : Nat)
    (s : CPU) : Prop where
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (rvSite l).offset
  row : (index l s).toNat = i
  count : (s.reg 23).toNat = n
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  data : Counter l s

section
variable {l : Loop} {p : Placement} {base : BitVec 64} {i n : Nat} {s t : CPU}

theorem Guard.run (h : Guard l p base i n s) :
    Path p base s (Crypto.Poly1305.RISCV64.observations (test l) s) (execute (test l) s) :=
  placed_test l base s h.profile h.pc h.code h.entry (granted l s h.data).1

theorem Guard.pair (h : Guard l p base i n s) (g : Guard l p base i n t)
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ es, Path p base s es (execute (test l) s) ∧
      Path p base t es (execute (test l) t) := by
  have traces := same_trace l s t (h.pc.trans g.pc.symm) stack
  have right := g.run
  rw [← traces.1] at right
  exact ⟨_,h.run,right⟩

theorem Guard.state (h : Guard l p base i n s) :
    let t := execute (test l) s
    t.pc = (if i < n then base + BitVec.ofNat 64 (rvSite l).offset + (if spill l then 6#64 else 4#64)
      else base + BitVec.ofNat 64 (rvSite l).stop) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.reg 23 = s.reg 23 ∧ index l t = index l s :=
  guard_state l h.pc h.row h.count

#print axioms Guard.run
#print axioms Guard.pair
#print axioms Guard.state
end

structure Back (l : Loop) (p : Placement) (base : BitVec 64) (i n : Nat)
    (s : CPU) : Prop where
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (rvSite l).backOffset
  row : (if spill l then s.reg 17 else s.reg 24).toNat = i
  count : (s.reg 23).toNat = n
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  data : Counter l s

section
variable {l : Loop} {p : Placement} {base : BitVec 64} {i n : Nat} {s t : CPU}

theorem Back.run (h : Back l p base i n s) :
    Path p base s (Crypto.Poly1305.RISCV64.observations (back l) s) (execute (back l) s) :=
  placed_back l base s h.profile h.pc h.code h.entry (granted l s h.data).2

theorem Back.pair (h : Back l p base i n s) (g : Back l p base i n t)
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ es, Path p base s es (execute (back l) s) ∧
      Path p base t es (execute (back l) t) := by
  have traces := same_trace l s t (h.pc.trans g.pc.symm) stack
  have right := g.run
  rw [← traces.2] at right
  exact ⟨_,h.run,right⟩

theorem Back.state (h : Back l p base i n s) (lt : i < n) :
    let t := execute (back l) s
    t.pc = base + BitVec.ofNat 64 (rvSite l).offset ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 23 = s.reg 23 ∧ (index l t).toNat = i+1 :=
  back_state l h.pc h.row h.count lt

theorem Back.frame (h : Back l p base i n s) (r : Region)
    (valid : (⟨s.reg 2+40,8⟩ : Region).Valid)
    (away : (⟨s.reg 2+40,8⟩ : Region).Disjoint r) :
    let t := execute (back l) s
    Path p base s (Crypto.Poly1305.RISCV64.observations (back l) s) (execute (back l) s) ∧
    ∀ q, r.Contains q → t.mem.cells q = s.mem.cells q := by
  refine ⟨h.run,?_⟩
  intro q hit
  rw [advance]
  unfold advanced
  split
  · exact BlsPairingCheck.outside_store _ _ valid q (fun bad => away q ⟨bad,hit⟩)
  · rfl

#print axioms Back.frame
#print axioms Back.run
#print axioms Back.pair
#print axioms Back.state
end
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
