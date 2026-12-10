import Proofs.BlsG1Uncompress.RISCVParserSetupReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def signStandardSetup : List Op := [address 10 2 48, address 11 2 192]

theorem sign_standard_setup_checked : checkFragment 0x134 signStandardSetup = true := by decide +kernel

structure SignStandardSetup (s t : CPU) : Prop where
  left : t.reg 10#5 = s.reg 2#5 + 48#64
  right : t.reg 11#5 = s.reg 2#5 + 192#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 4#64

theorem sign_standard_setup_effect (s : CPU) : SignStandardSetup s (execute signStandardSetup s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [signStandardSetup, execute, address, move,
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

def signStandardTarget (base : Addr) : Addr := base + BitVec.ofInt 64 riscvSignBitDelta
def signStandardResume (base : Addr) : Addr := base + 0x13c#64
def signStandardCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvSignBitDelta - 0x138)))))

theorem sign_standard_call_checked : checkFragment 0x138 [signStandardCall] = true := by decide +kernel

theorem sign_standard_call_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x138#64) :
    signStandardCall.step s = {s.put 1#5 (signStandardResume base) with pc := signStandardTarget base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvSignBitDelta - 0x138)} = _
  have destination : s.pc + BitVec.ofInt 64 (riscvSignBitDelta - 0x138) = signStandardTarget base := by
    rw [pc, signStandardTarget, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have next : s.pc + 4#64 = signStandardResume base := by
    simp [pc, signStandardResume, BitVec.add_assoc]
  rw [destination, next]

theorem sign_standard_call_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x138#64) (pcT : t.pc = base + 0x138#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events {s.put 1#5 (signStandardResume base) with pc := signStandardTarget base} ∧
      Replay base t events {t.put 1#5 (signStandardResume base) with pc := signStandardTarget base} := by
  have dataS : DataGrants [signStandardCall] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [signStandardCall] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay sign_standard_call_checked pcS imageS entryS dataS
  have right := fragment_replay sign_standard_call_checked pcT imageT entryT dataT
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := [signStandardCall]) (selected := []) (by decide +kernel) same
  rw [← flow.1] at right
  change Replay base s _ (signStandardCall.step s) at left
  change Replay base t _ (signStandardCall.step t) at right
  rw [sign_standard_call_effect base s pcS] at left
  rw [sign_standard_call_effect base t pcT] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def signStandardEntered (base : Addr) (s : CPU) : CPU :=
  {(execute signStandardSetup s).put 1#5 (signStandardResume base) with pc := signStandardTarget base}

private theorem sign_put_mem (q : CPU) (link pc : Addr) :
    ({q.put 1#5 link with pc := pc} : CPU).mem = q.mem := rfl

attribute [local irreducible] Crypto.AES128CTR.RISCV64.runDecoded Crypto.BlsFp2Sgn0.RISCV64.execute signStandardSetup

theorem sign_standard_entered (base : Addr) (s : CPU) :
    (signStandardEntered base s).pc = signStandardTarget base ∧
    (signStandardEntered base s).reg 1#5 = signStandardResume base ∧
    (signStandardEntered base s).reg 2#5 = s.reg 2#5 ∧
    (signStandardEntered base s).reg 10#5 = s.reg 2#5 + 48#64 ∧
    (signStandardEntered base s).reg 11#5 = s.reg 2#5 + 192#64 ∧
    (signStandardEntered base s).mem = s.mem := by
  have setup := sign_standard_setup_effect s
  have putRegs (u : CPU) :
      ({u.put 1#5 (signStandardResume base) with pc := signStandardTarget base} : CPU).reg 1#5 = signStandardResume base ∧
      ({u.put 1#5 (signStandardResume base) with pc := signStandardTarget base} : CPU).reg 2#5 = u.reg 2#5 ∧
      ({u.put 1#5 (signStandardResume base) with pc := signStandardTarget base} : CPU).reg 10#5 = u.reg 10#5 ∧
      ({u.put 1#5 (signStandardResume base) with pc := signStandardTarget base} : CPU).reg 11#5 = u.reg 11#5 := by
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have fields := putRegs (execute signStandardSetup s)
  refine ⟨rfl, fields.1, fields.2.1.trans setup.stack, fields.2.2.1.trans setup.left,
    fields.2.2.2.trans setup.right, ?_⟩
  exact (sign_put_mem (execute signStandardSetup s) (signStandardResume base) (signStandardTarget base)).trans setup.memory

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem sign_standard_entry_trace {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x134#64) (pcT : t.pc = base + 0x134#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (signStandardEntered base s) ∧ Replay base t events (signStandardEntered base t) := by
  have ds : DataGrants signStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants signStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay sign_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay sign_standard_setup_checked pcT imageT entryT dt
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have trace := (public_fragment (ops := signStandardSetup) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute signStandardSetup s).pc = base + 0x138#64 := by
    rw [(sign_standard_setup_effect s).pc, pcS, BitVec.add_assoc]; rfl
  have pt : (execute signStandardSetup t).pc = base + 0x138#64 := by
    rw [(sign_standard_setup_effect t).pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, callS, callT⟩ := sign_standard_call_paired _ _ ps pt is it es et
  exact ⟨_, (by rw [List.length_append, Crypto.AES128CTR.RISCV64.observations_length]; have setup := (by decide : signStandardSetup.length ≤ 100); omega), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64
