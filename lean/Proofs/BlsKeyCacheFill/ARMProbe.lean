import Proofs.BlsKeyCacheFill.ARMRegisters

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 650000

variable {s t u : State} {r : Request} {i : Nat}

def checkedKey (s : State) := runDecoded compareKey s

private theorem end_keeps (s : State) :
    let t := runDecoded compareEnd s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc + if s.readReg64 .x15 = 0#64 then 124#64 else 8#64 := by
  rw [compare_end]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem compared_effect (s : State) (readA : HasKey s.mem (s.readReg64 .x24 + 8#64))
    (readB : HasKey s.mem (s.readReg64 .x23)) :
    let t := checkedKey s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc + if differenceValue s = 0#64 then 208#64 else 92#64 := by
  have k := compare_all s readA readB
  have splitCode : compareKey = comparison ++ compareEnd := compare_bytes
  rw [checkedKey,splitCode,run_append]
  obtain ⟨h,m,pc⟩ := end_keeps (runDecoded comparison s)
  have keep : Steady s (runDecoded comparison s) := ⟨k.stack,k.keys,k.index,k.bound,k.cache,k.key,k.entry,k.live⟩
  refine ⟨keep.trans h,m.trans k.memory,?_⟩
  rw [pc,k.pc,k.diff,differenceValue]
  split <;> rw [BitVec.add_assoc] <;> rfl

def tagged (s : State) := runDecoded statusGate s
def probe (s : State) := if tag s = 0#64 then tagged s else checkedKey (tagged s)

theorem tagged_effect (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    Steady s (tagged s) ∧ (tagged s).mem = s.mem ∧
      (tagged s).pc = s.pc + if tag s = 0#64 then 100#64 else 8#64 := by
  rw [tagged,status_effect s read]
  refine ⟨?_,rfl,rfl⟩
  constructor <;> simp (config := {decide := true}) [Arm64.State.setPC,Arm64.State.writeReg64,
    Arm64.State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write]

theorem probe_effect (a : InSlot r i s) (read : s.mem.canRead (s.readReg64 .x24) 8 = true)
    (readA : HasKey s.mem (s.readReg64 .x24 + 8#64))
    (readB : HasKey s.mem (s.readReg64 .x23)) :
    Steady s (probe s) ∧ (probe s).mem = s.mem ∧
      (probe s).pc = s.pc + if (r.entryAt s.mem i).hit (r.keyAt s.mem i)
        then 216#64 else 100#64 := by
  obtain ⟨h,m,pc⟩ := tagged_effect s read
  by_cases empty : tag s = 0#64
  · have miss := mt a.hit.mp (fun z => z.1 empty)
    rw [probe,if_pos empty,if_neg miss]
    rw [if_pos empty] at pc
    exact ⟨h,m,pc⟩
  rw [if_neg empty] at pc
  rw [probe,if_neg empty]
  have e : (r.entryAt s.mem i).hit (r.keyAt s.mem i) ↔ differenceValue (tagged s) = 0#64 := by
    rw [a.hit,differenceValue,differenceValue,m,h.key,h.entry,and_iff_right empty]
  obtain ⟨k,n,q⟩ := compared_effect (tagged s) (by rw [m,h.entry];exact readA) (by rw [m,h.key];exact readB)
  refine ⟨h.trans k,n.trans m,?_⟩
  rw [q,pc]
  by_cases yes : differenceValue (tagged s) = 0#64
  · rw [if_pos yes,if_pos (e.mpr yes),BitVec.add_assoc]
    rfl
  · rw [if_neg yes,if_neg (mt e.mp yes),BitVec.add_assoc]
    rfl

end Crypto.BlsKeyCacheFill.ARM64
