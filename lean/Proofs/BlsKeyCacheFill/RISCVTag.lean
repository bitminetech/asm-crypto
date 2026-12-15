import Proofs.BlsKeyCacheFill.RISCVProbe

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

theorem Branch.steady (h : Branch s t) : Steady s t := by
  constructor <;> simp only [CPU.reg,h.regs]

theorem bad_tag (s : CPU) :
    let t := execute invalidEntry s
    Steady s t ∧ t.mem = s.mem.write64 (s.reg 26#5) 2 ∧ t.pc = s.pc+6#64 := by
  rw [store_bytes.2.2.1]
  obtain ⟨m,p,h⟩ := tag_effect s 2
  exact ⟨h,m,p⟩

theorem good_tag (s : CPU) :
    let t := execute validEntry s
    Steady s t ∧ t.mem = s.mem.write64 (s.reg 26#5) 1 ∧ t.pc = s.pc+14#64 := by
  have step : execute validEntry s = {(execute (storeStatus 1) s) with pc := (execute (storeStatus 1) s).pc+8#64} := by
    rw [store_bytes.2.1]
    simp only [execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  rw [step]
  obtain ⟨m,p,h⟩ := tag_effect s 1
  refine ⟨?_,m,?_⟩
  · exact ⟨h.stack,h.keys,h.index,h.bound,h.cache,h.key,h.entry⟩
  · simp only [p,BitVec.add_assoc]; rfl

def taggedKey (s : CPU) := execute branch (keyMove s)
def taggedPoint (s : CPU) := execute validEntry (pointMove s)

theorem key_step (s : CPU) (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6) :
    let t := taggedKey s
    Steady s t ∧ t.mem = Crypto.BlsFp12Conjugate.copyWords s.mem (s.reg 26#5+8#64) (s.reg 25#5) 6 ∧
      t.pc = s.pc + if s.reg 10#5 = 0#64 then 32#64 else 66#64 := by
  obtain ⟨h,m,p,status⟩ := key_move s buf
  have k := branch_effect (keyMove s)
  refine ⟨h.trans k.steady,k.mem.trans m,?_⟩
  rw [taggedKey,k.pc,p,status]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem point_step (s : CPU) (buf : Buffers (s.reg 26#5+56#64) (s.reg 2#5) 12) :
    let t := taggedPoint s
    Steady s t ∧ t.mem = (Crypto.BlsFp12Conjugate.copyWords s.mem
      (s.reg 26#5+56#64) (s.reg 2#5) 12).write64 (s.reg 26#5) 1 ∧ t.pc = s.pc+40#64 := by
  obtain ⟨h,m,p,_⟩ := point_move s buf
  obtain ⟨k,n,q⟩ := good_tag (pointMove s)
  refine ⟨h.trans k,?_,?_⟩
  · rw [taggedPoint,n,h.entry,m]
  · rw [taggedPoint,q,p,BitVec.add_assoc];rfl

end Crypto.BlsKeyCacheFill.RISCV64
