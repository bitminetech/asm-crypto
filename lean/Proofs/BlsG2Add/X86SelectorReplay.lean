import Proofs.BlsG2Add.X86CompareValue

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (LocalForm DataGrants operationChecked operation_checked)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

private def checkedMask (i : Instr) : Bool :=
  (List.ofFn (fun r : Fin 16 => GPR.ofNat r.val)).any
    (fun r => decide (i = setZero r ∨ i = extendZero r ∨ i = negateMask r ∨ i = ⟨.un .not .q (.reg r),i.len⟩))

private theorem accepted_mask {i : Instr} (h : checkedMask i = true) : MaskForm i := by
  obtain ⟨r,_,eq⟩ := List.any_eq_true.mp h
  rcases of_decide_eq_true eq with same | same | same | same
  · exact same ▸ .test r
  · exact same ▸ .extend r
  · exact same ▸ .negate r
  · have shape := MaskForm.invert r i.len
    rwa [← same] at shape

private theorem mask_pc {i : Instr} (h : MaskForm i) (s : Cpu) (live : s.ms = none) :
    (step i s).rip = s.rip+BitVec.ofNat 64 i.len := by
  cases h <;> simp [setZero,extendZero,negateMask,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,
    Cpu.setReg,Cpu.setRip,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setFlags]

def selectorEvents : List Instr → Cpu → List Event
  | [],_ => []
  | i::is,s => (s.rip,i,(access s i).getD []) :: selectorEvents is (step i s)

def selectorGrants (a : Authority) : List Instr → Cpu → Prop
  | [],_ => True
  | i::tail,s => (∃ data, access s i = some data ∧
      ∀ d ∈ data, ∀ p, DataByte d p → canonical p = true ∧ (if d.write then a.writable p else a.readable p)) ∧
    selectorGrants a tail (step i s)

def checkSelector : Nat → List Instr → Bool
  | _,[] => true
  | off,i::tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength selectedInstructions ∧ off < 2^64) &&
      (checkedMask i || (operationChecked i.op && !directCall i)) &&
      (tail.isEmpty || Crypto.X86_64.linear i) && checkSelector (off + i.len) tail

theorem selector_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkSelector off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (mapped : loaded selectedInstructions base s) (code : CodeAuthority selectedInstructions base a)
    (data : selectorGrants a ops s) (live : (execute ops s).ms = none) :
    LinkedReplay (family base) a s (selectorEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkSelector,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed,fits,bound⟩,forms⟩,linear⟩,rest⟩ := checked
    obtain ⟨⟨accesses,observed,grants⟩,later⟩ := data
    have allowed : PermittedAccesses a s i accesses := ⟨fun p hit => by
      obtain ⟨j,width,rfl⟩ := hit
      change j < i.len at width
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
      exact code.code _ (by omega),grants⟩
    have current := execute_live_before (i::tail) s live
    have shaped : Form () i ∧
        (Crypto.X86_64.linear i = true → (step i s).ms = none → (step i s).rip = s.rip+BitVec.ofNat 64 i.len) := by
      rcases Bool.or_eq_true_iff.mp forms with mask | normal
      · have info := accepted_mask mask
        exact ⟨.mask info,fun _ _ => mask_pc info s current⟩
      · obtain ⟨present,ordinary⟩ := Bool.and_eq_true_iff.mp normal
        have noCall (displacement : Val) : i.op ≠ .call (.rel displacement) := by
          intro call
          have callForm : directCall i = true := by unfold directCall; rw [call]
          rw [callForm] at ordinary
          cases ordinary
        have allowedForm : LocalForm i := operation_checked present
        exact ⟨.shared (.wrapper allowedForm noCall),fun lin next => allowedForm.next_pc current next lin⟩
    have fetched := fetch_loaded mapped pc bound parsed
    have stepped : LinkedReplay (family base) a s [(s.rip,i,accesses)] (step i s) :=
      .step (r := ()) current fetched shaped.1 observed allowed (.nil _)
    change LinkedReplay (family base) a s ((s.rip,i,(access s i).getD []) :: selectorEvents tail (step i s)) _
    rw [observed]
    cases tail with
    | nil => exact stepped
    | cons j js =>
      have nextLive := execute_live_before (j::js) (step i s) live
      have nextPC := shaped.2 (by simpa using linear) nextLive
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at nextPC
      exact stepped.append (ih rest nextPC (stepped.keeps_code code mapped) later live)

end Crypto.BlsG2Add.X86_64
