import Proofs.BlsFastAggregateVerifyCached.RISCVPublishMove

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.RISCV64 (keyStart copy_prefix_memory copy_prefix_registers CopyPrefixRegisters)
open Crypto.BlsFp12Conjugate (copyWords)


variable {s t : CPU}

theorem Branch.steady (h : Branch s t) : Steady s t := by
  constructor <;> simp only [CPU.reg,h.regs]

theorem good_tag (s : CPU) :
    let t := execute validEntry s
    Steady s t ∧ t.mem = s.mem.write64 (s.reg 26#5) 1 ∧ t.pc = s.pc+16#64 := by
  have step : execute validEntry s = {(execute (storeStatus 1) s) with pc := (execute (storeStatus 1) s).pc+10#64} := by
    simp only [validEntry,execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  rw [step]
  obtain ⟨m,p,h⟩ := tag_effect s 1
  refine ⟨?_,m,?_⟩
  · exact ⟨h.stack,h.keys,h.index,h.bound,h.cache,h.key,h.entry,h.signature,h.work,h.output,h.remaining,h.gp,h.tp⟩
  · rw [p,BitVec.add_assoc];rfl

theorem bad_tag (s : CPU) :
    let t := execute invalidEntry s
    Steady s t ∧ t.mem = s.mem.write64 (s.reg 26#5) 2 ∧ t.pc = s.pc+86#64 := by
  have step : execute invalidEntry s = {(execute (storeStatus 2) s) with pc := (execute (storeStatus 2) s).pc+80#64} := by
    simp only [invalidEntry,execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  rw [step]
  obtain ⟨m,p,h⟩ := tag_effect s 2
  refine ⟨?_,m,?_⟩
  · exact ⟨h.stack,h.keys,h.index,h.bound,h.cache,h.key,h.entry,h.signature,h.work,h.output,h.remaining,h.gp,h.tp⟩
  · rw [p,BitVec.add_assoc];rfl

def taggedKey (s : CPU) := execute branch (keyMove s)
def taggedPoint (s : CPU) := execute validEntry (pointMove s)

theorem key_step (s : CPU) (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6) :
    let t := taggedKey s
    Steady s t ∧ t.mem = Crypto.BlsFp12Conjugate.copyWords s.mem (s.reg 26#5+8#64) (s.reg 25#5) 6 ∧
      t.pc = s.pc + if s.reg 10#5 = 0#64 then 32#64 else 68#64 := by
  obtain ⟨h,m,p,status⟩ := key_move s buf
  have k := branch_effect (keyMove s)
  refine ⟨h.trans k.steady,k.mem.trans m,?_⟩
  rw [taggedKey,k.pc,p,status]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem point_step (s : CPU) (buf : Buffers (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12) :
    let t := taggedPoint s
    Steady s t ∧ t.mem = (Crypto.BlsFp12Conjugate.copyWords s.mem
      (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12).write64 (s.reg 26#5) 1 ∧ t.pc = s.pc+44#64 := by
  obtain ⟨h,m,p,_⟩ := point_move s buf
  obtain ⟨k,n,q⟩ := good_tag (pointMove s)
  refine ⟨h.trans k,?_,?_⟩
  · rw [taggedPoint,n,h.entry,m]
  · rw [taggedPoint,q,p,BitVec.add_assoc];rfl

#print axioms Branch.steady
#print axioms good_tag
#print axioms bad_tag
#print axioms key_step
#print axioms point_step

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish
