import Proofs.BlsKeyCacheFill.X86Registers

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 650000

variable {s t u : Cpu} {r : Request} {i : Nat}

def checkedKey (s : Cpu) := execute compareKey s

theorem compared_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip+380#64) = true) :
    let t := checkedKey s
    Steady s t ∧ t.mem = s.mem ∧ t.rip = s.rip + if differenceValue s = 0#64 then 380#64 else 73#64 := by
  have k := compare_all s live
  have splitCode : compareKey = comparison ++ compareEnd := compare_bytes
  rw [checkedKey,splitCode,execute_append]
  obtain ⟨p,regs,m,run⟩ := compare_end (execute comparison s) k.live (by
    rw [k.rip,BitVec.add_assoc]; exact target)
  refine ⟨?_,m.trans k.memory,?_⟩
  · constructor
    · rw [regs,k.stack]
    · rw [regs,k.keys]
    · rw [regs,k.index]
    · rw [regs,k.stop]
    · rw [regs,k.cache]
    · rw [regs,k.key]
    · rw [regs,k.entry]
    · exact run.trans live.symm
  · simp only [p,k.rip,k.zero,beq_iff_eq,differenceValue]
    split <;> rw [BitVec.add_assoc] <;> rfl

def tagged (s : Cpu) := execute statusGate s
def probe (s : Cpu) := if tag s = 0#64 then tagged s else checkedKey (tagged s)

theorem tagged_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip+79#64) = true) :
    Steady s (tagged s) ∧ (tagged s).mem = s.mem ∧
      (tagged s).rip = s.rip + if tag s = 0#64 then 79#64 else 6#64 := by
  obtain ⟨pc,regs,m,run⟩ := status_effect s live target
  rw [tagged]
  refine ⟨?_,m,pc⟩
  constructor <;> first | exact run.trans live.symm | rw [regs]

theorem probe_effect (a : InSlot r i s) (live : s.ms = none) (missPC : canonical (s.rip+79#64) = true)
    (hitPC : canonical (s.rip+386#64) = true) :
    Steady s (probe s) ∧ (probe s).mem = s.mem ∧
      (probe s).rip = s.rip + if (r.entryAt (byteView s.mem) i).hit (r.keyAt (byteView s.mem) i)
        then 386#64 else 79#64 := by
  obtain ⟨h,m,pc⟩ := tagged_effect s live missPC
  by_cases empty : tag s = 0#64
  · have miss := mt a.hit.mp (fun z => z.1 empty)
    rw [probe,if_pos empty,if_neg miss]
    rw [if_pos empty] at pc
    exact ⟨h,m,pc⟩
  rw [if_neg empty] at pc
  rw [probe,if_neg empty]
  have e : (r.entryAt (byteView s.mem) i).hit (r.keyAt (byteView s.mem) i) ↔ differenceValue (tagged s) = 0#64 := by
    rw [a.hit,differenceValue,differenceValue,m,h.key,h.entry,and_iff_right empty]
  obtain ⟨k,n,q⟩ := compared_effect (tagged s) (h.live.trans live) (by rw [pc,BitVec.add_assoc];exact hitPC)
  refine ⟨h.trans k,n.trans m,?_⟩
  rw [q,pc]
  by_cases yes : differenceValue (tagged s) = 0#64
  · rw [if_pos yes,if_pos (e.mpr yes),BitVec.add_assoc]
    rfl
  · rw [if_neg yes,if_neg (mt e.mp yes),BitVec.add_assoc]
    rfl

end Crypto.BlsKeyCacheFill.X86_64
