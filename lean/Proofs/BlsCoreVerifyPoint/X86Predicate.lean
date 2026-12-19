import Proofs.BlsCoreVerifyPoint.X86Subgroup
import Proofs.BlsCoreVerifyPoint.X86Jump

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

def destination (word : Val) : Nat := if word = 0 then 671 else 87

def testLog (base sp _word : Val) : List Event :=
  Wrapper.predicateEvents (base + 76#64) sp

theorem Progress.test (p : Entry l msg dst base fast auth a) (h : Progress l msg base a s 76)
    {word : Val} (value : (memory s).read64 (stack a).body = word) :
    ∃ u, LinkedReplay (profileWrapperFamily fast base) auth s (testLog base (stack a).body word) u ∧
      Routed l msg base a s u (destination word) := by
  have f := h.effect p
  have test := Wrapper.predicate_path (base := base) h.pc (p.image _ f) p.code h.regs.live p.failed
    (by rw [h.regs.stack];exact p.test)
  let u := execute [Wrapper.predicateTest, Wrapper.predicateBranch] s
  have r : Wrapper.PredicateRouted s u := test.2
  have equal : Wrapper.flag s = word := by
    unfold memory at value
    rw [← Crypto.X86_64.byteView_read64,← h.regs.stack] at value
    exact value
  have pos : u.rip = base + BitVec.ofNat 64 (destination word) := by
    rw [r.pc,h.pc,equal,BitVec.add_assoc]
    by_cases z : word = 0#64 <;> simp [destination,z]
  have after : memory u = memory s := by unfold memory;rw [r.memory]
  refine ⟨u,?_,⟨⟨?_,pos,by rw [after];exact h.trail⟩,after⟩⟩
  · unfold testLog
    rw [← h.pc,← h.regs.stack]
    exact test.1
  · refine ⟨?_,?_,?_,?_,?_,?_,r.live⟩
    · rw [r.registers];exact h.regs.stack
    · rw [r.registers];exact h.regs.key
    · rw [r.registers];exact h.regs.message
    · rw [r.registers];exact h.regs.signature
    · rw [r.registers];exact h.regs.work
    · rw [r.registers];exact h.regs.output

#print axioms Progress.test

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
