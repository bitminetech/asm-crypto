import Proofs.X25519Invert.ARM64PublicCall
import Proofs.X25519Invert.ARM64RoundValue

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters public_transfer replay_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (fragment_replay)

private theorem register20 {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (index : s.readReg64 .x20 = t.readReg64 .x20) : PublicRegisters [20#5] s t :=
  ⟨pc, sp, fun _ h => by simp only [List.mem_singleton] at h; subst_vars; exact index⟩

theorem table_is_public {s t : Arm64.State} (i : Fin 255) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (indexS : s.readReg64 .x20 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (readS : s.mem.canRead (tableAddress s i.val) 8 = true)
    (readT : t.mem.canRead (tableAddress t i.val) 8 = true)
    (wordS : s.mem.read64 (tableAddress s i.val) = exponentWord (i.val / 64))
    (wordT : t.mem.read64 (tableAddress t i.val) = exponentWord (i.val / 64))
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents exponentTest s = decodedEvents exponentTest t := by
  let a := execute setTableBase s
  let b := execute setTableBase t
  let j := execute selectLimb a
  let k := execute selectLimb b
  let x := execute readLimb j
  let y := execute readLimb k
  have pa := table_prefix_effect s i.isLt indexS readS wordS
  have pb := table_prefix_effect t i.isLt indexT readT wordT
  have aLive : a.status = .Running := by rw [show a = _ from set_table_base_effect s]; exact liveS
  have bLive : b.status = .Running := by rw [show b = _ from set_table_base_effect t]; exact liveT
  have jLive : j.status = .Running := by rw [show j = _ from select_limb_effect a]; exact aLive
  have kLive : k.status = .Running := by rw [show k = _ from select_limb_effect b]; exact bLive
  have xLive : x.status = .Running := pa.2.2.2.2.2.trans liveS
  have yLive : y.status = .Running := pb.2.2.2.2.2.trans liveT
  obtain ⟨baseObs, bases, _⟩ := public_transfer (known := [20#5]) (outputs := [9#5, 20#5])
    (i := setTableBase) (tail := []) (register20 pc sp (indexS.trans indexT.symm))
    (by intro impossible; contradiction) (by decide +kernel) aLive bLive
  obtain ⟨indexObs, indices, _⟩ := public_transfer (known := [9#5, 20#5]) (outputs := [9#5, 10#5])
    (i := selectLimb) (tail := []) bases (by intro impossible; contradiction) (by decide +kernel) jLive kLive
  obtain ⟨loadObs, loaded, _⟩ := public_transfer (known := [9#5, 10#5]) (outputs := [])
    (i := readLimb) (tail := []) indices (by intro impossible; contradiction) (by decide +kernel) xLive yLive
  have shiftObs : instructionObservation variableShift x = instructionObservation variableShift y := by
    unfold instructionObservation
    change (⟨x.pc, (execute variableShift x).pc, x.sp, (execute variableShift x).sp, []⟩ : InstructionObservation) =
      ⟨y.pc, (execute variableShift y).pc, y.sp, (execute variableShift y).sp, []⟩
    simp only [shift_effect, pc_advance]
    change (⟨x.pc, x.pc + 4#64, x.sp, x.sp, []⟩ : InstructionObservation) =
      ⟨y.pc, y.pc + 4#64, y.sp, y.sp, []⟩
    rw [loaded.pc, loaded.stack]
  have branch : (runDecoded exponentTest s).pc = (runDecoded exponentTest t).pc := by
    rw [table_branch s i.isLt indexS readS wordS, table_branch t i.isLt indexT readT wordT, pc]
  have branchObs : instructionObservation skipProduct (execute variableShift x) =
      instructionObservation skipProduct (execute variableShift y) := by
    unfold instructionObservation
    change (⟨(execute variableShift x).pc, (runDecoded exponentTest s).pc,
      (execute variableShift x).sp, (runDecoded exponentTest s).sp, []⟩ : InstructionObservation) =
      ⟨(execute variableShift y).pc, (runDecoded exponentTest t).pc,
        (execute variableShift y).sp, (runDecoded exponentTest t).sp, []⟩
    rw [branch, (table_stack s i.isLt indexS readS wordS).1, (table_stack t i.isLt indexT readT wordT).1, sp]
    have nextPC := congrArg InstructionObservation.nextPC shiftObs
    have nextSP := congrArg InstructionObservation.nextSP shiftObs
    change (execute variableShift x).pc = (execute variableShift y).pc at nextPC
    change (execute variableShift x).sp = (execute variableShift y).sp at nextSP
    rw [nextPC, nextSP]
  change [instructionObservation setTableBase s, instructionObservation selectLimb a,
    instructionObservation readLimb j, instructionObservation variableShift x,
    instructionObservation skipProduct (execute variableShift x)] =
    [instructionObservation setTableBase t, instructionObservation selectLimb b,
      instructionObservation readLimb k, instructionObservation variableShift y,
      instructionObservation skipProduct (execute variableShift y)]
  rw [baseObs, indexObs, loadObs, shiftObs, branchObs]

theorem latch_is_public {base : BitVec 64} {s t : Arm64.State} (i : Fin 255)
    (pcS : s.pc = base + 0x78#64) (pcT : t.pc = base + 0x78#64) (sp : s.sp = t.sp)
    (indexS : s.readReg64 .x20 = BitVec.ofNat 64 i.val) (indexT : t.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loadS : (image base).CodeLoaded s.mem) (loadT : (image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents advanceRound s = decodedEvents advanceRound t := by
  have afterS := (round_latch s i indexS).2.2.2.trans liveS
  have afterT := (round_latch t i indexT).2.2.2.trans liveT
  obtain ⟨_, a⟩ := fragment_replay fragments.2.2.2.2.2.2.1 pcS loadS afterS
  obtain ⟨_, b⟩ := fragment_replay fragments.2.2.2.2.2.2.1 pcT loadT afterT
  rw [← a.decoded_events, ← b.decoded_events]
  exact (replay_public a b (register20 (pcS.trans pcT.symm) sp (indexS.trans indexT.symm))
    (by intro impossible; contradiction) (by decide +kernel)).1

end Crypto.X25519.Invert.ARM64
