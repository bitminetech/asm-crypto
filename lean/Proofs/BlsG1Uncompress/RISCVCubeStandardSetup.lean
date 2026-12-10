import Proofs.BlsG1Uncompress.RISCVParserSetupReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def cubeStandardSetup : List Op := [address 10 2 144, address 11 2 0, address 12 2 48]

theorem cube_standard_setup_checked : checkFragment 0x110 cubeStandardSetup = true := by decide +kernel

structure CubeStandardSetup (s t : CPU) : Prop where
  left : t.reg 10#5 = s.reg 2#5 + 144#64
  right : t.reg 11#5 = s.reg 2#5
  output : t.reg 12#5 = s.reg 2#5 + 48#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 6#64

theorem cube_standard_setup_effect (s : CPU) : CubeStandardSetup s (execute cubeStandardSetup s) := by
  have zero := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [cubeStandardSetup, execute, address, move,
    Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, BitVec.add_assoc, zero]
  all_goals exact Crypto.RISCV64.reg_zero _

theorem cube_standard_setup_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x110#64) (pcT : t.pc = base + 0x110#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute cubeStandardSetup s) ∧
      Replay base t events (execute cubeStandardSetup t) ∧
      PublicFlow [0#5, 2#5, 9#5, 10#5, 11#5, 12#5, 18#5, 19#5]
        (execute cubeStandardSetup s) (execute cubeStandardSetup t) := by
  have ds : DataGrants cubeStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants cubeStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay cube_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay cube_standard_setup_checked pcT imageT entryT dt
  have flow := public_fragment (ops := cubeStandardSetup) (selected := [0#5, 2#5, 9#5, 10#5, 11#5, 12#5, 18#5, 19#5])
    (by decide +kernel) same
  rw [← flow.1] at right
  exact ⟨_, by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide, left, right, flow.2⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)

def cubeStandardTarget (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMulDelta
def cubeStandardResume (base : Addr) : Addr := base + 0x11a#64
def cubeStandardCall : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (riscvMulDelta - 0x116)))))

theorem cube_standard_call_checked : checkFragment 0x116 [cubeStandardCall] = true := by decide +kernel

theorem cube_standard_call_effect (base : Addr) (s : CPU) (pc : s.pc = base + 0x116#64) :
    cubeStandardCall.step s = {s.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (riscvMulDelta - 0x116)} = _
  have destination : s.pc + BitVec.ofInt 64 (riscvMulDelta - 0x116) = cubeStandardTarget base := by
    rw [pc, cubeStandardTarget, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
  have next : s.pc + 4#64 = cubeStandardResume base := by
    simp [pc, cubeStandardResume, BitVec.add_assoc]
  rw [destination, next]

theorem cube_standard_call_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x116#64) (pcT : t.pc = base + 0x116#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events {s.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} ∧
      Replay base t events {t.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} := by
  have dataS : DataGrants [cubeStandardCall] s := DataGrants.no_memory _ _ (by decide +kernel)
  have dataT : DataGrants [cubeStandardCall] t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay cube_standard_call_checked pcS imageS entryS dataS
  have right := fragment_replay cube_standard_call_checked pcT imageT entryT dataT
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have flow := public_fragment (ops := [cubeStandardCall]) (selected := []) (by decide +kernel) same
  rw [← flow.1] at right
  change Replay base s _ (cubeStandardCall.step s) at left
  change Replay base t _ (cubeStandardCall.step t) at right
  rw [cube_standard_call_effect base s pcS] at left
  rw [cube_standard_call_effect base t pcT] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), left, right⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def cubeStandardEntered (base : Addr) (s : CPU) : CPU :=
  {(execute cubeStandardSetup s).put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base}

theorem cube_standard_entered (base : Addr) (s : CPU) :
    (cubeStandardEntered base s).pc = cubeStandardTarget base ∧
    (cubeStandardEntered base s).reg 1#5 = cubeStandardResume base ∧
    (cubeStandardEntered base s).reg 2#5 = s.reg 2#5 ∧
    (cubeStandardEntered base s).reg 10#5 = s.reg 2#5 + 144#64 ∧
    (cubeStandardEntered base s).reg 11#5 = s.reg 2#5 ∧
    (cubeStandardEntered base s).reg 12#5 = s.reg 2#5 + 48#64 ∧
    (cubeStandardEntered base s).mem = s.mem := by
  have setup := cube_standard_setup_effect s
  have putRegs (u : CPU) :
      ({u.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} : CPU).reg 1#5 = cubeStandardResume base ∧
      ({u.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} : CPU).reg 2#5 = u.reg 2#5 ∧
      ({u.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} : CPU).reg 10#5 = u.reg 10#5 ∧
      ({u.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} : CPU).reg 11#5 = u.reg 11#5 ∧
      ({u.put 1#5 (cubeStandardResume base) with pc := cubeStandardTarget base} : CPU).reg 12#5 = u.reg 12#5 := by
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have fields := putRegs (execute cubeStandardSetup s)
  exact ⟨rfl, fields.1, fields.2.1.trans setup.stack, fields.2.2.1.trans setup.left,
    fields.2.2.2.1.trans setup.right, fields.2.2.2.2.trans setup.output, setup.memory⟩

theorem cube_standard_entry_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x110#64) (pcT : t.pc = base + 0x110#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (cubeStandardEntered base s) ∧ Replay base t events (cubeStandardEntered base t) := by
  obtain ⟨a, aLen, left, right, _⟩ := cube_standard_setup_paired s t pcS pcT same imageS imageT entryS entryT
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute cubeStandardSetup s).pc = base + 0x116#64 := by
    rw [(cube_standard_setup_effect s).pc, pcS, BitVec.add_assoc]; rfl
  have pt : (execute cubeStandardSetup t).pc = base + 0x116#64 := by
    rw [(cube_standard_setup_effect t).pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, callS, callT⟩ := cube_standard_call_paired _ _ ps pt is it es et
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem cube_standard_entry_trace {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x110#64) (pcT : t.pc = base + 0x110#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (cubeStandardEntered base s) ∧ Replay base t events (cubeStandardEntered base t) := by
  have ds : DataGrants cubeStandardSetup s := DataGrants.no_memory _ _ (by decide +kernel)
  have dt : DataGrants cubeStandardSetup t := DataGrants.no_memory _ _ (by decide +kernel)
  have left := fragment_replay cube_standard_setup_checked pcS imageS entryS ds
  have right := fragment_replay cube_standard_setup_checked pcT imageT entryT dt
  have same : PublicFlow [] s t := ⟨pcS.trans pcT.symm, by simp⟩
  have trace := (public_fragment (ops := cubeStandardSetup) (selected := []) (by decide +kernel) same).1
  rw [← trace] at right
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  have ps : (execute cubeStandardSetup s).pc = base + 0x116#64 := by
    rw [(cube_standard_setup_effect s).pc, pcS, BitVec.add_assoc]; rfl
  have pt : (execute cubeStandardSetup t).pc = base + 0x116#64 := by
    rw [(cube_standard_setup_effect t).pc, pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, callS, callT⟩ := cube_standard_call_paired _ _ ps pt is it es et
  exact ⟨_, (by rw [List.length_append, Crypto.AES128CTR.RISCV64.observations_length]; have setup := (by decide : cubeStandardSetup.length ≤ 100); omega), left.append callS, right.append callT⟩

end Crypto.BlsG1Uncompress.RISCV64
