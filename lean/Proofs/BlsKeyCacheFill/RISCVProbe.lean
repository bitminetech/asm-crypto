import Proofs.BlsKeyCacheFill.RISCVRegisters

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 650000

variable {s t u : CPU} {r : Request} {i : Nat}

def checkedKey (s : CPU) := execute compareEnd (comparison s)

private theorem end_keeps (s : CPU) :
    let t := execute compareEnd s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc + if s.reg 5#5 = 0#64 then 84#64 else 4#64 := by
  rw [compare_end]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem compared_effect (s : CPU) :
    let t := checkedKey s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc + if differenceValue s = 0#64 then 120#64 else 40#64 := by
  have k := compare_all s
  rw [checkedKey]
  obtain ⟨h,m,pc⟩ := end_keeps (comparison s)
  have keep : Steady s (comparison s) := ⟨k.stack,k.keys,k.index,k.bound,k.cache,k.key,k.entry⟩
  refine ⟨keep.trans h,m.trans k.memory,?_⟩
  rw [pc,k.atPC,k.diff,differenceValue]
  split <;> rw [BitVec.add_assoc] <;> rfl

def tagged (s : CPU) := execute statusGate s
def probe (s : CPU) := if tag s = 0#64 then tagged s else checkedKey (tagged s)

theorem tagged_effect (s : CPU) :
    Steady s (tagged s) ∧ (tagged s).mem = s.mem ∧
      (tagged s).pc = s.pc + if tag s = 0#64 then 48#64 else 8#64 := by
  rw [tagged,status_effect]
  refine ⟨?_,rfl,?_⟩
  · constructor <;> simp (config := {decide := true}) [CPU.reg,CPU.put,CPU.advance]
  · split <;> rfl

theorem probe_effect (a : InSlot r i s) :
    Steady s (probe s) ∧ (probe s).mem = s.mem ∧
      (probe s).pc = s.pc + if (r.entryAt s.mem i).hit (r.keyAt s.mem i)
        then 128#64 else 48#64 := by
  obtain ⟨h,m,pc⟩ := tagged_effect s
  by_cases empty : tag s = 0#64
  · have miss := mt a.hit.mp (fun z => z.1 empty)
    rw [probe,if_pos empty,if_neg miss]
    rw [if_pos empty] at pc
    exact ⟨h,m,pc⟩
  rw [if_neg empty] at pc
  rw [probe,if_neg empty]
  have e : (r.entryAt s.mem i).hit (r.keyAt s.mem i) ↔ differenceValue (tagged s) = 0#64 := by
    rw [a.hit,differenceValue,differenceValue,m,h.key,h.entry,and_iff_right empty]
  obtain ⟨k,n,q⟩ := compared_effect (tagged s)
  refine ⟨h.trans k,n.trans m,?_⟩
  rw [q,pc]
  by_cases yes : differenceValue (tagged s) = 0#64
  · rw [if_pos yes,if_pos (e.mpr yes),BitVec.add_assoc]
    rfl
  · rw [if_neg yes,if_neg (mt e.mp yes),BitVec.add_assoc]
    rfl

end Crypto.BlsKeyCacheFill.RISCV64
