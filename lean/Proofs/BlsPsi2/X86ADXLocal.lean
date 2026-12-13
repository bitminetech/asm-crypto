import Proofs.BlsPsi2.X86ADXInvocation
import Proofs.Poly1305.X86Fragments

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (DataGrants execute_live_before operationChecked operation_checked)

def straight : List Instr → Bool
  | [] => true
  | i::rest => decide (i ≠ setFinite ∧ i ≠ negateMask) && operationChecked i.op &&
      (rest.isEmpty || Crypto.X86_64.linear i) && straight rest

def localTrace : List Instr → Cpu → List Event
  | [],_ => []
  | i::tail,s =>
    (s.rip,i,(Crypto.Poly1305.X86_64.localAccesses s i).getD []) :: localTrace tail (step i s)

set_option maxRecDepth 16000 in
theorem walk_local {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkPacket off ops = true) (ordinary : straight ops = true)
    (pc : s.rip = base+BitVec.ofNat 64 off) (code : loaded x86ShaInstructions base s)
    (entry : CodeAuthority x86ShaInstructions base a) (data : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (wrapper base) a s (localTrace ops s) (execute ops s) := by
  induction ops generalizing off s with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkPacket,Bool.and_eq_true,decide_eq_true_eq] at checked
    simp only [straight,Bool.and_eq_true,decide_eq_true_eq] at ordinary
    obtain ⟨⟨⟨⟨decoded,fits⟩,bounded⟩,supported⟩,remain⟩ := checked
    obtain ⟨⟨⟨normal,op⟩,linear⟩,rest⟩ := ordinary
    obtain ⟨⟨data,seen,rights⟩,later⟩ := data
    have observed : observes s i = some data := by
      rw [observes,if_neg (not_or.mpr normal)]
      exact seen
    have current := execute_live_before (i::tail) s live
    have fetched := fetch_loaded code pc bounded decoded
    have form := supported_form supported
    have permissions : Crypto.HMACSHA256.X86_64.PermittedAccesses a s i data := ⟨packet_fetched_bytes pc entry fits, rights⟩
    have here : LinkedReplay (wrapper base) a s [(s.rip,i,data)] (step i s) :=
      .step (r := ()) current fetched form observed permissions (.nil _)
    simp only [localTrace,seen,Option.getD_some]
    cases tail with
    | nil => exact here
    | cons j js =>
      have remainingLive := execute_live_before (j::js) (step i s) live
      have shape := operation_checked op
      have next := shape.next_pc current remainingLive (by simpa using linear)
      rw [pc,BitVec.add_assoc,← BitVec.ofNat_add] at next
      have remains := ih remain rest next (here.keeps_code entry code) later live
      exact here.append remains

theorem enter_straight : straight enter = true := by decide +kernel
theorem affine_straight : straight affineArgs = true := by decide +kernel
theorem scale_straight : straight scaleArgs = true := by decide +kernel
theorem neg_straight : straight negArgs = true := by decide +kernel
theorem select_straight (y : Bool) : straight (selectArgs y) = true := by cases y <;> decide +kernel
theorem leave_straight : straight leave = true := by decide +kernel

end Crypto.BlsPsi2.X86_64.ADX
