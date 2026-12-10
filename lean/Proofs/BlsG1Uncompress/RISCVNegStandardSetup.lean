import Proofs.BlsG1Uncompress.RISCVParserSetupReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def negStandardSetup : List Op := [address 10 2 144, address 11 2 48]

theorem neg_standard_setup_checked : checkFragment 0x166 negStandardSetup = true := by decide +kernel

structure NegStandardSetup (s t : CPU) : Prop where
  left : t.reg 10#5 = s.reg 2#5 + 144#64
  right : t.reg 11#5 = s.reg 2#5 + 48#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 4#64

theorem neg_standard_setup_effect (s : CPU) : NegStandardSetup s (execute negStandardSetup s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [negStandardSetup, execute, address, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, zero]
  all_goals exact Crypto.RISCV64.reg_zero _

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)

def negStandardTarget (base : Addr) : Addr := base + BitVec.ofInt 64 riscvNegDelta
def negStandardResume (base : Addr) : Addr := base + 0x16e#64
def negStandardCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvNegDelta - 0x16a)))))

theorem neg_standard_call_checked : checkFragment 0x16a [negStandardCall] = true := by decide +kernel

theorem neg_standard_call_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x16a#64) :
    negStandardCall.step s = {s.put 1#5 (negStandardResume base) with pc := negStandardTarget base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvNegDelta - 0x16a)} = _
  have destination : s.pc + BitVec.ofInt 64 (riscvNegDelta - 0x16a) = negStandardTarget base := by
    rw [pc, negStandardTarget, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have next : s.pc + 4#64 = negStandardResume base := by
    simp [pc, negStandardResume, BitVec.add_assoc]
  rw [destination, next]

theorem neg_standard_call_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x16a#64) (pcT : t.pc = base + 0x16a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events {s.put 1#5 (negStandardResume base) with pc := negStandardTarget base} ∧
      Replay base t events {t.put 1#5 (negStandardResume base) with pc := negStandardTarget base} := by
  have dataS : DataGrants [negStandardCall] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [negStandardCall] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay neg_standard_call_checked pcS imageS entryS dataS
  have right := fragment_replay neg_standard_call_checked pcT imageT entryT dataT
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := [negStandardCall]) (selected := []) (by decide +kernel) same
  rw [← flow.1] at right
  change Replay base s _ (negStandardCall.step s) at left
  change Replay base t _ (negStandardCall.step t) at right
  rw [neg_standard_call_effect base s pcS] at left
  rw [neg_standard_call_effect base t pcT] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def negStandardEntered (base : Addr) (s : CPU) : CPU :=
  {(execute negStandardSetup s).put 1#5 (negStandardResume base) with pc := negStandardTarget base}

private theorem neg_put_mem (q : CPU) (link pc : Addr) :
    ({q.put 1#5 link with pc := pc} : CPU).mem = q.mem := rfl

attribute [local irreducible] Crypto.AES128CTR.RISCV64.runDecoded Crypto.BlsFp2Sgn0.RISCV64.execute negStandardSetup

theorem neg_standard_entered (base : Addr) (s : CPU) :
    (negStandardEntered base s).pc = negStandardTarget base ∧
    (negStandardEntered base s).reg 1#5 = negStandardResume base ∧
    (negStandardEntered base s).reg 2#5 = s.reg 2#5 ∧
    (negStandardEntered base s).reg 10#5 = s.reg 2#5 + 144#64 ∧
    (negStandardEntered base s).reg 11#5 = s.reg 2#5 + 48#64 ∧
    (negStandardEntered base s).mem = s.mem := by
  have setup := neg_standard_setup_effect s
  have putRegs (u : CPU) :
      ({u.put 1#5 (negStandardResume base) with pc := negStandardTarget base} : CPU).reg 1#5 = negStandardResume base ∧
      ({u.put 1#5 (negStandardResume base) with pc := negStandardTarget base} : CPU).reg 2#5 = u.reg 2#5 ∧
      ({u.put 1#5 (negStandardResume base) with pc := negStandardTarget base} : CPU).reg 10#5 = u.reg 10#5 ∧
      ({u.put 1#5 (negStandardResume base) with pc := negStandardTarget base} : CPU).reg 11#5 = u.reg 11#5 := by
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have fields := putRegs (execute negStandardSetup s)
  refine ⟨rfl, fields.1, fields.2.1.trans setup.stack, fields.2.2.1.trans setup.left,
    fields.2.2.2.trans setup.right, ?_⟩
  exact (neg_put_mem (execute negStandardSetup s) (negStandardResume base) (negStandardTarget base)).trans setup.memory

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem neg_standard_entry_trace {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x166#64) (pcT : t.pc = base + 0x166#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (negStandardEntered base s) ∧ Replay base t events (negStandardEntered base t) := by
  have ds : DataGrants negStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants negStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay neg_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay neg_standard_setup_checked pcT imageT entryT dt
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have trace := (public_fragment (ops := negStandardSetup) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute negStandardSetup s).pc = base + 0x16a#64 := by
    rw [(neg_standard_setup_effect s).pc, pcS, BitVec.add_assoc]; rfl
  have pt : (execute negStandardSetup t).pc = base + 0x16a#64 := by
    rw [(neg_standard_setup_effect t).pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, callS, callT⟩ := neg_standard_call_paired _ _ ps pt is it es et
  exact ⟨_, (by rw [List.length_append, Crypto.AES128CTR.RISCV64.observations_length]; have setup := (by decide : negStandardSetup.length ≤ 100); omega), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64
