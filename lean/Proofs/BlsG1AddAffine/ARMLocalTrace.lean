import Proofs.BlsG1AddAffine.ARMPostIndexTrace
import Proofs.BlsG1AddAffine.ARMStageTrace

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister checkPublicTransfer public_transfer needsFlags)
open Crypto.Poly1305.ARM64 (Replay)

def nextPublic (known : List (BitVec 5)) (i : Instr) : List (BitVec 5) :=
  ((List.range 31).map (BitVec.ofNat 5)).filter fun r =>
    ((resultSources i r).map (List.all · (publicRegister known))).getD false

def publicCode : List (BitVec 5) → List Instr → Bool
  | _, [] => true
  | known, i :: tail =>
    match postIndexInfo i with
    | some (ptr, written) =>
      publicRegister known (.gpr ptr) && !needsFlags tail && publicCode (afterPost known written) tail
    | none =>
      checkPublicTransfer known (nextPublic known i) i (needsFlags tail) && publicCode (nextPublic known i) tail

theorem local_events {image : Arm64.Program} {s t outS outT : State} {ops : List Instr}
    {left right : List InstructionObservation} {known : List (BitVec 5)}
    (runS : Replay image s ops left outS) (runT : Replay image t ops right outT)
    (same : PublicRegisters known s t) (flags : needsFlags ops = true → s.pstate = t.pstate)
    (checked : publicCode known ops = true) :
    left = right ∧ outS.pc = outT.pc ∧ outS.sp = outT.sp := by
  induction runS generalizing t outT right known with
  | nil => cases runT; exact ⟨rfl,same.pc,same.stack⟩
  | @step _ _ i ops _ _ _ _ rest ih =>
    cases runT with
    | step _ _ _ other =>
      simp only [publicCode] at checked
      cases form : postIndexInfo i with
      | none =>
        rw [form] at checked
        obtain ⟨test, tail⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨head, ready, flags⟩ := public_transfer same flags test rest.running other.running
        obtain ⟨events,pc,sp⟩ := ih other ready flags tail
        exact ⟨congrArg₂ List.cons head events,pc,sp⟩
      | some spec =>
        obtain ⟨ptr,written⟩ := spec
        rw [form] at checked
        obtain ⟨test, tail⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨agrees, noFlags⟩ := Bool.and_eq_true_iff.mp test
        obtain ⟨head, ready⟩ := post_index_public form same agrees rest.running other.running
        obtain ⟨events,pc,sp⟩ := ih other ready (by intro h; rw [h] at noFlags; cases noFlags) tail
        exact ⟨congrArg₂ List.cons head events,pc,sp⟩

private theorem replay_prefix {image : Arm64.Program} {s out : State} {first last : List Instr}
    {trace : List InstructionObservation} (run : Replay image s (first ++ last) trace out) :
    ∃ head tail, Replay image s first head (runDecoded first s) ∧
      Replay image (runDecoded first s) last tail out ∧ trace = head ++ tail := by
  induction first generalizing s trace with
  | nil => exact ⟨[],trace,.nil _ run.running,run,rfl⟩
  | cons op rest ih =>
    cases run with
    | step live declared fetched later =>
      obtain ⟨head,tail,first,last,same⟩ := ih later
      exact ⟨_,_,.step live declared fetched first,last,congrArg (_ :: ·) same⟩

theorem conditional_events {image : Arm64.Program} {s t outS outT : State} {front : List Instr}
    {d : BitVec 64} {left right : List InstructionObservation}
    (runS : Replay image s (front ++ [.bCond .NE d]) left outS)
    (runT : Replay image t (front ++ [.bCond .NE d]) right outT)
    (same : PublicRegisters [19,20,21] s t)
    (checks : publicCode [19,20,21] front = true) (noFlags : needsFlags front = false)
    (next : outS.pc = outT.pc) (stack : outS.sp = outT.sp) : left = right := by
  obtain ⟨headS, tailS, first, lastS, eqS⟩ := replay_prefix runS
  obtain ⟨headT, tailT, second, lastT, eqT⟩ := replay_prefix runT
  obtain ⟨head, lastPC, lastSP⟩ := local_events first second same
    (by intro requested; rw [noFlags] at requested; cases requested) checks
  have branch : tailS = tailT := by
    cases lastS with
    | step _ _ _ finalS =>
      cases lastT with
      | step _ _ _ finalT =>
        cases finalS
        cases finalT
        have observed : instructionObservation (.bCond .NE d) (runDecoded front s) =
            instructionObservation (.bCond .NE d) (runDecoded front t) := by
          simp only [instructionObservation, InstructionObservation.mk.injEq]
          exact ⟨lastPC,next,lastSP,stack,rfl⟩
        rw [observed]
  rw [eqS,eqT,head,branch]

theorem same_pointers {base : BitVec 64} {i j s t : State} {off : Nat}
    (same : layout i = layout j) (a : AtWrapper base i s off) (b : AtWrapper base j t off) :
    PublicRegisters [19,20,21] s t := by
  refine ⟨a.pc.trans b.pc.symm, a.pointers.work.trans ((congrArg Layout.work same).trans b.pointers.work.symm), ?_⟩
  intro r member
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact a.pointers.dst.trans ((congrArg Layout.destination same).trans b.pointers.dst.symm)
  · exact a.pointers.first.trans ((congrArg Layout.first same).trans b.pointers.first.symm)
  · exact a.pointers.second.trans ((congrArg Layout.second same).trans b.pointers.second.symm)

theorem local_code_checked :
    publicCode [19,20,21] scanZero = true ∧
    publicCode [19,20,21] (compareField 0 48) = true ∧
    publicCode [19,20,21] (compareField 48 96) = true ∧
    publicCode [19,20,21] (copyResult .x21 0 6 ++ writeOne 152 96 ++ [.b 776]) = true ∧
    publicCode [19,20,21] (writeOne 456 0 ++ writeOne 492 48 ++ zeroZ ++ [.b 420]) = true ∧
    publicCode [19,20,21] (copyResult .sp 480 9) = true ∧
    publicCode [19,20,21] doubleArgs = true := by decide +kernel

end Crypto.BlsG1AddAffine.ARM64
