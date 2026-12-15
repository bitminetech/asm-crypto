import Proofs.BlsKeyCacheFill.ARMProbe

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

theorem checked_branch (s : State) :
    let t := runDecoded branch s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc + (if s.readReg64 .x0 = 0#64 then 8#64 else 68#64) ∧
      t.readReg64 .x9 = 2#64 := by
  rw [branch_effect]
  refine ⟨?_,rfl,rfl,?_⟩
  · constructor <;> simp (config := {decide := true}) [State.setPC,State.writeReg64,State.readReg64,
      Arm64.RegFile.read,Arm64.RegFile.write]
  simp (config := {decide := true}) [State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write]

theorem good_tag (s : State) :
    let t := runDecoded setValid s
    Steady s t ∧ t.mem = s.mem ∧ t.pc = s.pc+4#64 ∧ t.readReg64 .x9 = 1#64 := by
  rw [valid_effect]
  refine ⟨?_,rfl,rfl,?_⟩
  · constructor <;> simp (config := {decide := true}) [State.advancePC,State.writeReg64,State.readReg64,
      Arm64.RegFile.read,Arm64.RegFile.write]
  simp (config := {decide := true}) [State.advancePC,State.writeReg64,State.readReg64,
    Arm64.RegFile.read,Arm64.RegFile.write]

theorem point_step (s : State)
    (b : Buffers (s.readReg64 .x24+56#64) s.sp 12)
    (a : CopyAccess s.mem (s.readReg64 .x24+56#64) s.sp 12) :
    let t := runDecoded copyPoint s
    Steady s t ∧ t.mem = Crypto.BlsFp12Conjugate.copyWords s.mem (s.readReg64 .x24+56#64) s.sp 12 ∧
      t.pc = s.pc+60#64 ∧ t.readReg64 .x9 = 1#64 := by
  have bytes : copyPoint = pointMove ++ setValid := store_bytes.2.1
  rw [bytes,run_append]
  obtain ⟨h,m,p⟩ := point_move s b a
  obtain ⟨k,n,q,v⟩ := good_tag (runDecoded pointMove s)
  refine ⟨h.trans k,n.trans m,?_,v⟩
  rw [q,p,BitVec.add_assoc];rfl

theorem store_status (s : State) (write : s.mem.canWrite (s.readReg64 .x24) 8 = true) :
    let t := runDecoded storeStatus s
    Steady s t ∧ t.mem = s.mem.write64 (s.readReg64 .x24) (s.readReg64 .x9) ∧ t.pc = s.pc+4#64 := by
  rw [tag_effect s write]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem key_step (s : State) (write : s.mem.canWrite (s.readReg64 .x24) 8 = true)
    (b : Buffers (s.readReg64 .x24+8#64) (s.readReg64 .x23) 6)
    (a : CopyAccess (s.mem.write64 (s.readReg64 .x24) (s.readReg64 .x9))
      (s.readReg64 .x24+8#64) (s.readReg64 .x23) 6) :
    let t := runDecoded storeEntry s
    Steady s t ∧ t.mem = Crypto.BlsFp12Conjugate.copyWords
      (s.mem.write64 (s.readReg64 .x24) (s.readReg64 .x9)) (s.readReg64 .x24+8#64) (s.readReg64 .x23) 6 ∧
      t.pc = s.pc+36#64 := by
  have bytes : storeEntry = storeStatus ++ keyMove := by rw [store_bytes.2.2.1,keyMove,List.append_assoc]
  rw [bytes,run_append]
  obtain ⟨h,m,p⟩ := store_status s write
  obtain ⟨k,n,q⟩ := key_move (runDecoded storeStatus s) (by rw [h.entry,h.key];exact b)
    (by rw [h.entry,h.key,m];exact a)
  refine ⟨h.trans k,?_,?_⟩
  · rw [n,m,h.entry,h.key]
  · rw [q,p,BitVec.add_assoc];rfl

end Crypto.BlsKeyCacheFill.ARM64
