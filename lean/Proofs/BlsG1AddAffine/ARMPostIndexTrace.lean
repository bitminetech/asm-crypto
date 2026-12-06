import Proofs.BlsG1AddAffine.ARMLocalPath
import Proofs.AES128CTR.ARM64PublicFragment

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister)
open Crypto.ChaCha20.ARM64 (execute)

private theorem write_pc_read (s : State) (r : BitVec 5) :
    s.advancePC.readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem data_pair {s t : State} {i : Instr} {base : BitVec 5}
    (same : s.readReg64 (.gpr base) = t.readReg64 (.gpr base)) (shape : accessRegisters i = [.gpr base]) :
    dataAccesses i s = dataAccesses i t := by
  apply dataAccesses_eq_of_registers
  intro r used
  rw [shape] at used
  obtain rfl := List.mem_singleton.mp used
  exact same

private theorem load_form (base : BitVec 5) (d : BitVec 64) (a b : BitVec 5) (s : State)
    (live : (execute (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr base) d)) s).status = .Running) :
    execute (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr base) d)) s =
      (((s.writeReg64 (.gpr base) (s.readReg64 (.gpr base)+d)).writeReg64 (.gpr a)
        (s.mem.read64 (s.readReg64 (.gpr base)))).writeReg64 (.gpr b)
        (s.mem.read64 (s.readReg64 (.gpr base)+8))).advancePC := by
  simp only [execute,Arm64.execInstWithSvc,Arm64.execLdp,Arm64.checkAddrSPAligned,Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned,Arm64.evalAddrMode,Arm64.MemWidth.bytes,Arm64.Memory.readSized] at live ⊢
  repeat' split at live <;> simp_all [State.setStatus,State.readReg,State.writeReg]

private theorem store_form (base : BitVec 5) (d : BitVec 64) (a b : Reg) (s : State)
    (live : (execute (.stp .W64 a b (.PostIndex (.gpr base) d)) s).status = .Running) :
    execute (.stp .W64 a b (.PostIndex (.gpr base) d)) s =
      ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr base)) (s.readReg64 a)).write64
        (s.readReg64 (.gpr base)+8) (s.readReg64 b))).writeReg64
        (.gpr base) (s.readReg64 (.gpr base)+d)).advancePC := by
  simp only [execute,Arm64.execInstWithSvc,Arm64.execStp,Arm64.checkAddrSPAligned,Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned,Arm64.evalAddrMode,Arm64.MemWidth.bytes,Arm64.Memory.writeSized] at live ⊢
  repeat' split at live <;> simp_all [State.setStatus]

def postIndexInfo : Instr → Option (BitVec 5 × List (BitVec 5))
  | .ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr base) _) => some (base,[a,b])
  | .stp .W64 _ _ (.PostIndex (.gpr base) _) => some (base,[])
  | _ => none

def afterPost (known : List (BitVec 5)) (written : List (BitVec 5)) :=
  known.filter fun r => !written.contains r && r != 31#5

theorem post_index_public {s t : State} {i : Instr} {known : List (BitVec 5)}
    {base : BitVec 5} {written : List (BitVec 5)}
    (form : postIndexInfo i = some (base,written))
    (same : PublicRegisters known s t) (ptr : publicRegister known (.gpr base) = true)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧
      PublicRegisters (afterPost known written) (execute i s) (execute i t) := by
  cases i <;> try simp [postIndexInfo] at form
  case ldp w sign a b addr =>
    cases w <;> cases sign <;> cases a <;> cases b <;> cases addr <;> try simp [postIndexInfo] at form
    rename_i a b p d
    cases p <;> try simp [postIndexInfo] at form
    rename_i p
    obtain ⟨rfl,rfl⟩ := form
    have pointerEq := same.agrees (.gpr p) ptr
    have data := data_pair pointerEq (show accessRegisters (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr p) d)) = _ from rfl)
    have hs := load_form p d a b s liveS
    have ht := load_form p d a b t liveT
    refine ⟨?_, ?_⟩
    · change (⟨s.pc, (execute _ s).pc, s.sp, (execute _ s).sp, _⟩ : InstructionObservation) =
        ⟨t.pc, (execute _ t).pc, t.sp, (execute _ t).sp, _⟩
      rw [hs, ht, data]
      simp [State.writeReg64,State.advancePC,same.pc,same.stack]
    · rw [hs,ht]
      refine ⟨by simp [State.writeReg64,State.advancePC,same.pc],
        by simp [State.writeReg64,State.advancePC,same.stack],?_⟩
      intro r hit
      have info : r ∈ known ∧ r ≠ a ∧ r ≠ b ∧ r ≠ 31#5 := by
        simpa [afterPost, and_assoc, ne_comm] using hit
      have prior := same.values r info.1
      simp [write_pc_read,trace_read_write_reg64,info.2.2.2,info.2.1.symm,info.2.2.1.symm,pointerEq,prior]
  case stp w a b addr =>
    cases w <;> cases addr <;> try simp [postIndexInfo] at form
    rename_i p d
    cases p <;> try simp [postIndexInfo] at form
    rename_i p
    obtain ⟨rfl,rfl⟩ := form
    have pointerEq := same.agrees (.gpr p) ptr
    have data := data_pair pointerEq (show accessRegisters (.stp .W64 a b (.PostIndex (.gpr p) d)) = _ from rfl)
    have hs := store_form p d a b s liveS
    have ht := store_form p d a b t liveT
    refine ⟨?_, ?_⟩
    · change (⟨s.pc, (execute _ s).pc, s.sp, (execute _ s).sp, _⟩ : InstructionObservation) =
        ⟨t.pc, (execute _ t).pc, t.sp, (execute _ t).sp, _⟩
      rw [hs, ht, data]
      simp [State.writeReg64,State.advancePC,State.setMem,same.pc,same.stack]
    · rw [hs,ht]
      refine ⟨by simp [State.writeReg64,State.advancePC,State.setMem,same.pc],
        by simp [State.writeReg64,State.advancePC,State.setMem,same.stack],?_⟩
      intro r hit
      have info : r ∈ known ∧ r ≠ 31#5 := by simpa [afterPost] using hit
      have prior := same.values r info.1
      simp only [write_pc_read,trace_read_write_reg64 _ _ _ r info.2]
      rw [pointerEq]
      change (if Reg.gpr p = .gpr r then _ else s.readReg64 (.gpr r)) =
        (if Reg.gpr p = .gpr r then _ else t.readReg64 (.gpr r))
      rw [prior]

end Crypto.BlsG1AddAffine.ARM64
