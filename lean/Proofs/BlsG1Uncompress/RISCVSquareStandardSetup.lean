import Proofs.BlsG1Uncompress.RISCVParserSetupReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def squareStandardSetup : List Op := [address 10 2 0, address 11 2 0, address 12 2 144]

theorem square_standard_setup_checked : checkFragment 0x106 squareStandardSetup = true := by decide +kernel

structure SquareStandardSetup (s t : CPU) : Prop where
  left : t.reg 10#5 = s.reg 2#5
  right : t.reg 11#5 = s.reg 2#5
  output : t.reg 12#5 = s.reg 2#5 + 144#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 6#64

theorem square_standard_setup_effect (s : CPU) : SquareStandardSetup s (execute squareStandardSetup s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [squareStandardSetup, execute, address, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, zero]
  all_goals exact Crypto.RISCV64.reg_zero _

theorem square_standard_setup_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x106#64) (pcT : t.pc = base + 0x106#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute squareStandardSetup s) ∧
      Replay base t events (execute squareStandardSetup t) ∧
      PublicFlow [0#5, 2#5, 9#5, 10#5, 11#5, 12#5, 18#5, 19#5]
        (execute squareStandardSetup s) (execute squareStandardSetup t) := by
  have ds : DataGrants squareStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants squareStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay square_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay square_standard_setup_checked pcT imageT entryT dt
  have flow := public_fragment (ops := squareStandardSetup) (selected := [0#5, 2#5, 9#5, 10#5, 11#5, 12#5, 18#5, 19#5])
    (by decide +kernel) same
  rw [← flow.1] at right
  exact ⟨_, by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide, left, right, flow.2⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)

def squareStandardTarget (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMulDelta
def squareStandardResume (base : Addr) : Addr := base + 0x110#64
def squareStandardCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvMulDelta - 0x10c)))))

theorem square_standard_call_checked : checkFragment 0x10c [squareStandardCall] = true := by decide +kernel

theorem square_standard_call_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x10c#64) :
    squareStandardCall.step s = {s.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvMulDelta - 0x10c)} = _
  have destination : s.pc + BitVec.ofInt 64 (riscvMulDelta - 0x10c) = squareStandardTarget base := by
    rw [pc, squareStandardTarget, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have next : s.pc + 4#64 = squareStandardResume base := by
    simp [pc, squareStandardResume, BitVec.add_assoc]
  rw [destination, next]

theorem square_standard_call_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x10c#64) (pcT : t.pc = base + 0x10c#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events {s.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} ∧
      Replay base t events {t.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} := by
  have dataS : DataGrants [squareStandardCall] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [squareStandardCall] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay square_standard_call_checked pcS imageS entryS dataS
  have right := fragment_replay square_standard_call_checked pcT imageT entryT dataT
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := [squareStandardCall]) (selected := []) (by decide +kernel) same
  rw [← flow.1] at right
  change Replay base s _ (squareStandardCall.step s) at left
  change Replay base t _ (squareStandardCall.step t) at right
  rw [square_standard_call_effect base s pcS] at left
  rw [square_standard_call_effect base t pcT] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def squareStandardEntered (base : Addr) (s : CPU) : CPU :=
  {(execute squareStandardSetup s).put 1#5 (squareStandardResume base) with pc := squareStandardTarget base}

theorem square_standard_entered (base : Addr) (s : CPU) :
    (squareStandardEntered base s).pc = squareStandardTarget base ∧
    (squareStandardEntered base s).reg 1#5 = squareStandardResume base ∧
    (squareStandardEntered base s).reg 2#5 = s.reg 2#5 ∧
    (squareStandardEntered base s).reg 10#5 = s.reg 2#5 ∧
    (squareStandardEntered base s).reg 11#5 = s.reg 2#5 ∧
    (squareStandardEntered base s).reg 12#5 = s.reg 2#5 + 144#64 ∧
    (squareStandardEntered base s).mem = s.mem := by
  have setup := square_standard_setup_effect s
  have putRegs (u : CPU) :
      ({u.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} : CPU).reg 1#5 = squareStandardResume base ∧
      ({u.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} : CPU).reg 2#5 = u.reg 2#5 ∧
      ({u.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} : CPU).reg 10#5 = u.reg 10#5 ∧
      ({u.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} : CPU).reg 11#5 = u.reg 11#5 ∧
      ({u.put 1#5 (squareStandardResume base) with pc := squareStandardTarget base} : CPU).reg 12#5 = u.reg 12#5 := by
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have fields := putRegs (execute squareStandardSetup s)
  exact ⟨rfl, fields.1, fields.2.1.trans setup.stack, fields.2.2.1.trans setup.left,
    fields.2.2.2.1.trans setup.right, fields.2.2.2.2.trans setup.output, setup.memory⟩

theorem square_standard_entry_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x106#64) (pcT : t.pc = base + 0x106#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (squareStandardEntered base s) ∧ Replay base t events (squareStandardEntered base t) := by
  obtain ⟨a, aLen, left, right, _⟩ := square_standard_setup_paired s t pcS pcT same imageS imageT entryS entryT
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute squareStandardSetup s).pc = base + 0x10c#64 := by
    rw [(square_standard_setup_effect s).pc, pcS, BitVec.add_assoc]; rfl
  have pt : (execute squareStandardSetup t).pc = base + 0x10c#64 := by
    rw [(square_standard_setup_effect t).pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, callS, callT⟩ := square_standard_call_paired _ _ ps pt is it es et
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem square_standard_entry_trace {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x106#64) (pcT : t.pc = base + 0x106#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (squareStandardEntered base s) ∧ Replay base t events (squareStandardEntered base t) := by
  have ds : DataGrants squareStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants squareStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay square_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay square_standard_setup_checked pcT imageT entryT dt
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have trace := (public_fragment (ops := squareStandardSetup) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute squareStandardSetup s).pc = base + 0x10c#64 := by
    rw [(square_standard_setup_effect s).pc, pcS, BitVec.add_assoc]; rfl
  have pt : (execute squareStandardSetup t).pc = base + 0x10c#64 := by
    rw [(square_standard_setup_effect t).pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, callS, callT⟩ := square_standard_call_paired _ _ ps pt is it es et
  exact ⟨_, (by rw [List.length_append, Crypto.AES128CTR.RISCV64.observations_length]; have setup := (by decide : squareStandardSetup.length ≤ 100); omega), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64
