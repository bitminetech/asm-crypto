import Proofs.BlsFastAggregateVerifyCached.X86PublishMove

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Poly1305.X86_64 (execute_append)
variable {s t : Cpu}

def copyKey := keyMove ++ gate
def validEntry := pointMove ++ setValid

theorem Branch.steady (h : Branch s t) (live : s.ms = none) : Steady s t := by
  constructor <;> first | exact h.live.trans live.symm | rw [h.regs]

theorem good_tag (s : Cpu) (live : s.ms = none) (dest : canonical (s.rip+21#64) = true) :
    let t := execute setValid s
    Steady s t ∧ byteView t.mem = (byteView s.mem).write64 (s.regs.get .r15) 1 ∧ t.rip = s.rip+21#64 := by
  rw [setValid,execute_append,tag_effect s 1 live]
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_jmp_rel _ (by exact live) (by
    change canonical (s.rip+7#64+2#64+12) = true
    simpa [BitVec.add_assoc] using dest)]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,byteView_write64 _ _ _,?_⟩
  simp [BitVec.add_assoc]

theorem bad_tag (s : Cpu) (live : s.ms = none) (dest : canonical (s.rip+157#64) = true) :
    let t := execute setInvalid s
    Steady s t ∧ byteView t.mem = (byteView s.mem).write64 (s.regs.get .r15) 2 ∧ t.rip = s.rip+157#64 := by
  rw [setInvalid,execute_append,tag_effect s 2 live]
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_jmp_rel _ (by exact live) (by
    change canonical (s.rip+7#64+5#64+145) = true
    simpa [BitVec.add_assoc] using dest)]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,byteView_write64 _ _ _,?_⟩
  simp [BitVec.add_assoc]

def taggedKey (s : Cpu) := execute copyKey s
def taggedPoint (s : Cpu) := execute validEntry s

theorem key_step (s : Cpu) (live : s.ms = none) (dest : canonical (s.rip+292#64) = true)
    (buf : Buffers (s.regs.get .r15+8#64) (s.regs.get .r14) 6) :
    let t := taggedKey s
    Steady s t ∧ byteView t.mem = Crypto.BlsFp12Conjugate.copyWords (byteView s.mem)
      (s.regs.get .r15+8#64) (s.regs.get .r14) 6 ∧
      t.rip = s.rip + if s.regs.get .rax = 0#64 then 103#64 else 292#64 := by
  have bytes : copyKey = keyMove ++ gate := rfl
  rw [taggedKey,bytes,execute_append]
  obtain ⟨h,m,p,status⟩ := key_move s live buf
  have ok := h.live.trans live
  have k := branch (execute keyMove s) ok (by rw [p,BitVec.add_assoc];exact dest)
  refine ⟨h.trans (k.steady ok),(congrArg byteView k.mem).trans m,?_⟩
  rw [k.pc,p,status]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem point_step (s : Cpu) (live : s.ms = none) (dest : canonical (s.rip+201#64) = true)
    (buf : Buffers (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12) :
    let t := taggedPoint s
    Steady s t ∧ byteView t.mem = (Crypto.BlsFp12Conjugate.copyWords (byteView s.mem)
      (s.regs.get .r15+56#64) (s.regs.get .rsp + 144#64) 12).write64 (s.regs.get .r15) 1 ∧ t.rip = s.rip+201#64 := by
  have bytes : validEntry = pointMove ++ setValid := rfl
  rw [taggedPoint,bytes,execute_append]
  obtain ⟨h,m,p,_⟩ := point_move s live buf
  obtain ⟨k,n,q⟩ := good_tag (execute pointMove s) (h.live.trans live) (by rw [p,BitVec.add_assoc];exact dest)
  refine ⟨h.trans k,?_,?_⟩
  · rw [n,h.entry,m]
  · rw [q,p,BitVec.add_assoc];rfl

#print axioms Branch.steady
#print axioms good_tag
#print axioms bad_tag
#print axioms key_step
#print axioms point_step

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
