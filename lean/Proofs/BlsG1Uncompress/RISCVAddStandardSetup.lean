import Proofs.BlsG1Uncompress.RISCVCubeStandardSetup

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def addStandardSetup : List Op := [address 10 2 48, insn (.auipc 11 0x9000) 4,
  insn (.addi 11 11 (-764#64)) 4, address 12 2 144]

theorem add_standard_setup_checked : checkFragment 0x11a addStandardSetup = true := by decide +kernel

def addStandardTarget (base : Addr) : Addr := base + BitVec.ofInt 64 riscvAddDelta
def addStandardResume (base : Addr) : Addr := base + 0x12a#64
def addStandardCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvAddDelta - 0x126)))))

theorem add_standard_call_checked : checkFragment 0x126 [addStandardCall] = true := by decide +kernel

def addStandardEntered (base : Addr) (s : CPU) : CPU :=
  {(execute addStandardSetup s).put 1#5 (addStandardResume base) with pc := addStandardTarget base}

theorem add_standard_setup_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x11a#64) :
    (execute addStandardSetup s).reg 10#5 = s.reg 2#5 + 48#64 ∧
    (execute addStandardSetup s).reg 11#5 = base + BitVec.ofNat 64 riscvFourDelta ∧
    (execute addStandardSetup s).reg 12#5 = s.reg 2#5 + 144#64 ∧
    (execute addStandardSetup s).reg 2#5 = s.reg 2#5 ∧
    (execute addStandardSetup s).mem = s.mem ∧
    (execute addStandardSetup s).pc = s.pc + 12#64 := by
  have zero := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [addStandardSetup, execute, address, move, insn,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, zero, pc, riscvFourDelta]
  all_goals first | exact Crypto.RISCV64.reg_zero _ | bv_decide

theorem add_standard_call_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x126#64) :
    addStandardCall.step s = {s.put 1#5 (addStandardResume base) with pc := addStandardTarget base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvAddDelta - 0x126)} = _
  have destination : s.pc + BitVec.ofInt 64 (riscvAddDelta - 0x126) = addStandardTarget base := by
    rw [pc, addStandardTarget, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have next : s.pc + 4#64 = addStandardResume base := by simp [pc, addStandardResume, BitVec.add_assoc]
  rw [destination, next]


theorem add_standard_entered (base : Addr) (s : CPU) (pc : s.pc = base + 0x11a#64) :
    (addStandardEntered base s).pc = addStandardTarget base ∧
    (addStandardEntered base s).reg 1#5 = addStandardResume base ∧
    (addStandardEntered base s).reg 2#5 = s.reg 2#5 ∧
    (addStandardEntered base s).reg 10#5 = s.reg 2#5 + 48#64 ∧
    (addStandardEntered base s).reg 11#5 = base + BitVec.ofNat 64 riscvFourDelta ∧
    (addStandardEntered base s).reg 12#5 = s.reg 2#5 + 144#64 ∧
    (addStandardEntered base s).mem = s.mem := by
  have setup := add_standard_setup_effect base s pc
  have putRegs (u : CPU) :
      ({u.put 1#5 (addStandardResume base) with pc := addStandardTarget base} : CPU).reg 1#5 = addStandardResume base ∧
      ({u.put 1#5 (addStandardResume base) with pc := addStandardTarget base} : CPU).reg 2#5 = u.reg 2#5 ∧
      ({u.put 1#5 (addStandardResume base) with pc := addStandardTarget base} : CPU).reg 10#5 = u.reg 10#5 ∧
      ({u.put 1#5 (addStandardResume base) with pc := addStandardTarget base} : CPU).reg 11#5 = u.reg 11#5 ∧
      ({u.put 1#5 (addStandardResume base) with pc := addStandardTarget base} : CPU).reg 12#5 = u.reg 12#5 := by
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have fields := putRegs (execute addStandardSetup s)
  exact ⟨rfl, fields.1, fields.2.1.trans setup.2.2.2.1, fields.2.2.1.trans setup.1,
    fields.2.2.2.1.trans setup.2.1, fields.2.2.2.2.trans setup.2.2.1, setup.2.2.2.2.1⟩

theorem add_standard_entry_trace {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x11a#64) (pcT : t.pc = base + 0x11a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (addStandardEntered base s) ∧ Replay base t events (addStandardEntered base t) := by
  have ds : DataGrants addStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants addStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay add_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay add_standard_setup_checked pcT imageT entryT dt
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have trace := (public_fragment (ops := addStandardSetup) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute addStandardSetup s).pc = base + 0x126#64 := by
    rw [(add_standard_setup_effect base s pcS).2.2.2.2.2, pcS, BitVec.add_assoc]; rfl
  have pt : (execute addStandardSetup t).pc = base + 0x126#64 := by
    rw [(add_standard_setup_effect base t pcT).2.2.2.2.2, pcT, BitVec.add_assoc]; rfl
  have dataS : DataGrants [addStandardCall] (execute addStandardSetup s) := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [addStandardCall] (execute addStandardSetup t) := DataGrants.no_memory _ _ (by decide +kernel)
  have callS := fragment_replay add_standard_call_checked ps is es dataS
  have callT := fragment_replay add_standard_call_checked pt it et dataT
  have flow : PublicFlow [] (execute addStandardSetup s) (execute addStandardSetup t) := ⟨ps.trans pt.symm, by simp⟩
  have sameCall := (public_fragment (ops := [addStandardCall]) (selected := []) (by decide +kernel) flow).1
  rw [← sameCall] at callT
  change Replay base _ _ (addStandardCall.step (execute addStandardSetup s)) at callS
  change Replay base _ _ (addStandardCall.step (execute addStandardSetup t)) at callT
  rw [add_standard_call_effect base _ ps] at callS
  rw [add_standard_call_effect base _ pt] at callT
  exact ⟨_, (by simp only [List.length_append, Crypto.AES128CTR.RISCV64.observations_length]; decide), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64
