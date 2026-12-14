import Proofs.BlsG1AddAffine.X86ADXStageTrace
import Proofs.BlsG1AddAffine.X86ADXEmitPaths
import Proofs.AES128CTR.X86PublicFragment

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64 (Event linear ScalarLeaf)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.AES128CTR.X86_64 (PublicRegisters publicAccesses public_accesses publicAddress keepsRegister keeps_register
  CtrLocalForm ctrAccesses ctr_scalar_accesses)
open Crypto.P256.ModAdd.X86_64 (LocalForm operationChecked operation_checked)

def publicLea (known : List GPR) (i : Instr) : Option GPR :=
  match i.op with
  | .lea .q dst ea =>
    if !ea.lock && publicAddress known ⟨false,ea,0⟩ then some dst else none
  | _ => none

def keepAfter (known : List GPR) (i : Instr) (r : GPR) : Bool :=
  match publicLea known i with
  | some dst => decide (dst ≠ r)
  | none => keepsRegister r i

def nextPublic (known : List GPR) (i : Instr) : List GPR :=
  (publicLea known i).toList ++ known.filter (keepAfter known i)

def simplePublic : Op → Bool
  | .mov .. | .lea .. | .bin .xor .. => true
  | _ => false

def localPublic : List GPR → List Instr → Bool
  | _, [] => true
  | known, i :: tail => operationChecked i.op && simplePublic i.op && linear i && publicAccesses known i && localPublic (nextPublic known i) tail

local instance : LawfulBEq GPR where
  eq_of_beq := by intro a b eq; cases a <;> cases b <;> first | rfl | cases eq
  rfl := by intro a; cases a <;> rfl

private theorem offset_public {known : List GPR} {s t : Cpu} (same : PublicRegisters known s t)
    (ea : Ea) (checked : publicAddress known ⟨false,ea,0⟩ = true) (len : Nat) :
    ea.offset s (s.rip+BitVec.ofNat 64 len) = ea.offset t (t.rip+BitVec.ofNat 64 len) := by
  simp only [publicAddress,Bool.and_eq_true,Bool.or_eq_true] at checked
  obtain ⟨_, rip | ⟨base,index⟩⟩ := checked
  · simp [Ea.offset,rip,same.pc]
  · have baseEq : (ea.base.map s.regs.get).getD 0 = (ea.base.map t.regs.get).getD 0 := by
      cases found : ea.base with
      | none => rfl
      | some r => exact same.values r (List.contains_iff_mem.mp (by simpa [found] using base))
    have indexEq : (ea.index.map (fun r => s.regs.get r * ea.scale.toVal)).getD 0 =
        (ea.index.map (fun r => t.regs.get r * ea.scale.toVal)).getD 0 := by
      cases found : ea.index with
      | none => rfl
      | some r =>
        apply congrArg (· * ea.scale.toVal)
        exact same.values r (List.contains_iff_mem.mp (by simpa [found] using index))
    unfold Ea.offset
    simp only [same.pc]
    split
    · rfl
    · cases left : ea.base <;> cases right : ea.index <;> simp_all

private theorem lea_agrees {known : List GPR} {s t : Cpu} {i : Instr} {r : GPR}
    (same : PublicRegisters known s t) (ok : publicLea known i = some r)
    (ls : s.ms = none) (lt : t.ms = none) : (step i s).regs.get r = (step i t).regs.get r := by
  rcases i with ⟨op,len⟩
  cases op <;> simp [publicLea] at ok
  case lea size dst ea =>
    cases size <;> simp [publicLea] at ok
    obtain ⟨⟨lock,publicEA⟩,rfl⟩ := ok
    have offset := offset_public same ea publicEA len
    rw [step_lea _ _ _ ls lock,step_lea _ _ _ lt lock]
    simp [offset,Cpu.setReg,Value.writeView_q,Regs.get_set_same]

private theorem kept_reg {known : List GPR} {s : Cpu} {i : Instr} {r : GPR}
    (kept : keepAfter known i r = true) (live : s.ms = none) : (step i s).regs.get r = s.regs.get r := by
  unfold keepAfter at kept
  cases h : publicLea known i with
  | none =>
    rw [h] at kept
    exact keeps_register _ _ _ kept
  | some dst =>
    rw [h] at kept
    have different : dst ≠ r := of_decide_eq_true kept
    rcases i with ⟨op,len⟩
    cases op <;> simp [publicLea] at h
    case lea size reg ea =>
      cases size <;> simp [publicLea] at h
      obtain ⟨⟨lock,_⟩,rfl⟩ := h
      rw [step_lea _ _ _ live lock]
      simp [Cpu.setReg,Value.writeView_q,Regs.get_set_ne, different]

private theorem local_data {known : List GPR} {s t : Cpu} (same : PublicRegisters known s t)
    {i : Instr} (form : LocalForm i) (simple : simplePublic i.op = true) (check : publicAccesses known i = true) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s i = Crypto.P256.ModAdd.X86_64.dataAccesses t i := by
  cases form with
  | scalar leaf =>
    rw [Crypto.P256.ModAdd.X86_64.scalar_accesses leaf, Crypto.P256.ModAdd.X86_64.scalar_accesses leaf,
      ← ctr_scalar_accesses leaf, ← ctr_scalar_accesses leaf]
    exact public_accesses same i (.scalar leaf) check
  | select condition dst source width unlocked shape =>
    subst i
    cases simple
  | selectRegister _ _ _ _ shape => subst i; rfl

theorem local_trace {known : List GPR} {ops : List Instr} {s t : Cpu}
    (same : PublicRegisters known s t) (checked : localPublic known ops = true)
    (left : (execute ops s).ms = none) (right : (execute ops t).ms = none) :
    wrapperEvents ops s = wrapperEvents ops t := by
  induction ops generalizing s t known with
  | nil => rfl
  | cons i tail ih =>
    simp only [localPublic,Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨typed,simple⟩,linear⟩,observation⟩,rest⟩ := checked
    have safe := operation_checked typed
    have ls : (execute tail (step i s)).ms = none := left
    have lt : (execute tail (step i t)).ms = none := right
    have runningS := execute_live_before (i::tail) s left
    have runningT := execute_live_before (i::tail) t right
    have after : PublicRegisters (nextPublic known i) (step i s) (step i t) := by
      refine ⟨?_,?_⟩
      · rw [safe.next_pc runningS (execute_live_before tail _ ls) linear,
          safe.next_pc runningT (execute_live_before tail _ lt) linear,same.pc]
      · intro r hit
        rcases List.mem_append.mp hit with added | kept
        · have identified : publicLea known i = some r := by
            cases h : publicLea known i
            · rw [h] at added
              cases added
            · rw [h] at added
              have identical := List.mem_singleton.mp added
              rw [identical]
          exact lea_agrees same identified runningS runningT
        · obtain ⟨member,checked⟩ := List.mem_filter.mp kept
          rw [kept_reg checked runningS,kept_reg checked runningT,same.values r member]
    simp only [wrapperEvents,same.pc,local_data same safe simple observation,ih after rest ls lt]

theorem copy_public_modules :
    localPublic [.rbx,.rsp] resultCopy = true ∧
    localPublic [.rbx,.r12] affineCopy = true ∧
    localPublic [.rbx] (emitOneCode 0x102 96) = true ∧
    localPublic [.rbx] (emitOneCode 0x28f 0) = true ∧
    localPublic [.rbx] (emitOneCode 0x2c7 48) = true ∧
    localPublic [.rbx] emitZeroCode = true := by decide +kernel

end Crypto.BlsG1AddAffine.X86_64.ADX
