import Proofs.BlsG2Add.ARMPredicates
import Proofs.BlsG1AddAffine.ARMLocalTrace

set_option autoImplicit false
set_option maxRecDepth 17500
set_option maxHeartbeats 9500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister checkPublicTransfer public_transfer needsFlags)
open Crypto.BlsG1AddAffine.ARM64 (nextPublic postIndexInfo afterPost post_index_public)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ChaCha20.ARM64 (execute)

def maskInfo : Instr → Option (BitVec 5)
  | .condSelect .W64 .CSINV (.gpr r) .xzr .xzr .NE => some r
  | _ => none

private theorem mask_shape {i : Instr} {r : BitVec 5} (h : maskInfo i = some r) : i = flagMask (.gpr r) := by
  cases i <;> try simp [maskInfo] at h
  case condSelect width op dst lhs rhs cond =>
    cases width <;> cases op <;> cases dst <;> cases lhs <;> cases rhs <;> cases cond <;>
      simp_all [maskInfo,flagMask]

private theorem mask_public {s t : State} {known : List (BitVec 5)} (r : BitVec 5)
    (same : PublicRegisters known s t) :
    instructionObservation (flagMask (.gpr r)) s = instructionObservation (flagMask (.gpr r)) t ∧
    PublicRegisters (afterPost known [r]) (execute (flagMask (.gpr r)) s) (execute (flagMask (.gpr r)) t) := by
  have seen (u : State) : instructionObservation (flagMask (.gpr r)) u = ⟨u.pc,u.pc+4#64,u.sp,u.sp,[]⟩ := by
    change (⟨u.pc,(execute (flagMask (.gpr r)) u).pc,u.sp,
      (execute (flagMask (.gpr r)) u).sp,[]⟩ : InstructionObservation) = _
    rw [flag_mask_step]
    rfl
  refine ⟨by rw [seen,seen,same.pc,same.stack],?_⟩
  rw [flag_mask_step,flag_mask_step]
  refine ⟨congrArg (·+4#64) same.pc,same.stack,?_⟩
  intro k held
  simp only [afterPost,List.mem_filter,List.contains_cons,List.contains_nil,Bool.or_false,
    Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_eq_false_iff_ne] at held
  obtain ⟨known,other,_⟩ := held
  have unchanged (u : State) (v : BitVec 64) :
      ((u.writeReg64 (.gpr r) v).advancePC).readReg64 (.gpr k) = u.readReg64 (.gpr k) := by
    simp [State.advancePC,State.readReg64,State.writeReg64,State.setPC,Arm64.RegFile.write,
      Arm64.RegFile.read,other]
    by_cases z : r = 31#5 <;> simp [z,other]
  rw [unchanged,unchanged]
  exact same.values k known

def predicateCode : List (BitVec 5) → List Instr → Bool
  | _,[] => true
  | known,i::tail =>
    match maskInfo i with
    | some r => !needsFlags tail && predicateCode (afterPost known [r]) tail
    | none =>
      match postIndexInfo i with
      | some (ptr,written) => publicRegister known (.gpr ptr) && !needsFlags tail &&
          predicateCode (afterPost known written) tail
      | none => checkPublicTransfer known (nextPublic known i) i (needsFlags tail) &&
          predicateCode (nextPublic known i) tail

theorem predicate_events {image : Arm64.Program} {s t outS outT : State} {ops : List Instr}
    {left right : List InstructionObservation} {known : List (BitVec 5)}
    (runS : Replay image s ops left outS) (runT : Replay image t ops right outT)
    (same : PublicRegisters known s t) (flags : needsFlags ops = true → s.pstate = t.pstate)
    (checked : predicateCode known ops = true) : left = right := by
  induction runS generalizing t outT right known with
  | nil => cases runT; rfl
  | @step _ _ i ops _ _ _ _ rest ih =>
    cases runT with
    | step _ _ _ other =>
      simp only [predicateCode] at checked
      cases mask : maskInfo i with
      | some r =>
        rw [mask] at checked
        obtain ⟨guard,tail⟩ := Bool.and_eq_true_iff.mp checked
        have shape := mask_shape mask
        have ⟨head,ready⟩ := shape ▸ mask_public r same
        have events := ih other ready (by intro h; rw [h] at guard; cases guard) tail
        exact congrArg₂ List.cons head events
      | none =>
        rw [mask] at checked
        cases form : postIndexInfo i with
        | none =>
          rw [form] at checked
          obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp checked
          obtain ⟨head,ready,flags⟩ := public_transfer same flags test rest.running other.running
          exact congrArg₂ List.cons head (ih other ready flags tail)
        | some spec =>
          obtain ⟨ptr,written⟩ := spec
          rw [form] at checked
          obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp checked
          obtain ⟨agrees,guard⟩ := Bool.and_eq_true_iff.mp test
          obtain ⟨head,ready⟩ := post_index_public form same agrees rest.running other.running
          exact congrArg₂ List.cons head (ih other ready (by intro h; rw [h] at guard; cases guard) tail)

end Crypto.BlsG2Add.ARM64
