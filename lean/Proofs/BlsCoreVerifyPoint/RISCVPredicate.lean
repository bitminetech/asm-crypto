import Proofs.BlsCoreVerifyPoint.RISCVSubgroup
import Proofs.BlsCoreVerifyPoint.RISCVJump

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

def destination (word : Addr) : Nat := if word = 0 then 220 else 70

def testLog (base sp _word : Addr) : List (List Access) :=
  [[Access.fetch (base + 64#64) 2,Access.read (sp + 0#64) .double],
    [Access.fetch (base + 64#64 + 2#64) 4]]

theorem Progress.test (p : Entry l msg dst base a) (h : Progress l msg base a s 64)
    {word : Addr} (value : (memory s).read64 (stack a).body = word) :
    ∃ u, Replay base s (testLog base (stack a).body word) u ∧
      Routed l msg base a s u (destination word) := by
  have f := h.effect p
  have path := Wrapper.predicate_path (base := base) s h.pc (p.image _ f) (p.code _ f)
    (by rw [h.regs.stack];exact retained_access f.access _ p.test)
  let u := execute [Wrapper.subgroupFlag,Wrapper.subgroupGuard] s
  obtain ⟨pc,sp,reg,mem⟩ := Wrapper.subgroup_branch (base := base) h.pc
  have eq : s.mem.read64 (s.reg 2#5) = word := by rw [h.regs.stack];exact value
  have pos : u.pc = base + BitVec.ofNat 64 (destination word) := by
    refine pc.trans ?_
    rw [eq]
    by_cases z : word = 0#64 <;> simp [destination,z]
  have after : memory u = memory s := mem
  refine ⟨u,?_,⟨⟨⟨sp.trans h.regs.stack,?_,?_,?_,?_,?_⟩,pos,by rw [after];exact h.trail⟩,after⟩⟩
  · unfold testLog
    rw [← h.pc,← h.regs.stack]
    exact path
  · exact (reg 9 (by decide)).trans h.regs.key
  · exact (reg 18 (by decide)).trans h.regs.message
  · exact (reg 19 (by decide)).trans h.regs.signature
  · exact (reg 20 (by decide)).trans h.regs.work
  · exact (reg 21 (by decide)).trans h.regs.output

#print axioms Progress.test

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
