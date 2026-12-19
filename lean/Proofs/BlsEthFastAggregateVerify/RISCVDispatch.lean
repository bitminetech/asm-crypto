import Proofs.BlsEthFastAggregateVerify.RISCVLinked
import Proofs.BlsEthFastAggregateVerify.RISCVHeaderReplay
import Proofs.AES128CTR.RISCV64PublicFragment
import Proofs.AES128CTR.RISCV64OperandGrants

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64
open Crypto.BlsEthFastAggregateVerify.Image

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment observations observations_length runDecoded run_append)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


inductive CallSite where
  | core

def CallSite.start (_ : CallSite) : Nat := 52
def CallSite.offset (_ : CallSite) : Nat := riscvCall

def CallSite.delta (_ : CallSite) := riscvCoreDelta
def CallSite.arguments (_ : CallSite) : List Op := [.core (Crypto.Poly1305.RISCV64.scalar (.addi 13 13 8) 2)]

def CallSite.call (site : CallSite) : Op :=
  .core (.core (.core (.jal 1 (BitVec.ofInt 64 (site.delta - site.offset)))))

def CallSite.invoke (site : CallSite) := site.arguments ++ [site.call]

def entered (site : CallSite) (base : Addr) (s : CPU) : CPU :=
  {(execute site.arguments s).put 1#5 (base + BitVec.ofNat 64 (site.offset + 4)) with
    pc := base + BitVec.ofInt 64 site.delta}

theorem invoke_checked (site : CallSite) : checkFragment site.start site.invoke = true := by
  cases site; decide +kernel

theorem invoke_effect (site : CallSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    runDecoded site.invoke s = entered site base s := by
  let args := execute site.arguments s
  have callPC : args.pc = base + BitVec.ofNat 64 site.offset := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have atTarget : args.pc + BitVec.ofInt 64 (site.delta - site.offset) = base + BitVec.ofInt 64 site.delta := by
    rw [callPC, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have resume : args.pc + 4#64 = base + BitVec.ofNat 64 (site.offset + 4) := by
    rw [callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [CallSite.invoke, run_append]
  change {args.put 1#5 (args.pc + 4#64) with pc := args.pc + BitVec.ofInt 64 (site.delta - site.offset)} = _
  rw [resume, atTarget]
  rfl

theorem invoke_paired {base : Addr} (site : CallSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 site.start) (pcT : t.pc = base + BitVec.ofNat 64 site.start)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length = 2 ∧ Replay base s events (entered site base s) ∧
      Replay base t events (entered site base t) := by
  have grants (u : CPU) : DataGrants site.invoke u := by
    apply DataGrants.no_memory
    cases site; decide +kernel
  have left := fragment_replay (invoke_checked site) pcS imageS entryS (grants s)
  have right := fragment_replay (invoke_checked site) pcT imageT entryT (grants t)
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := site.invoke) (selected := []) (by cases site; decide +kernel) same
  rw [invoke_effect site base s pcS] at left
  rw [← flow.1, invoke_effect site base t pcT] at right
  exact ⟨_, (by rw [observations_length]; cases site; decide), left, right⟩

#print axioms invoke_checked
#print axioms invoke_effect
#print axioms invoke_paired

end Crypto.BlsEthFastAggregateVerify.RISCV64
