import Proofs.X25519Mul.X86Public
import Proofs.BlsFpPow.X86Linked
import Proofs.BlsFpPow.X86MovingCopy

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (PermittedAccesses returnCode)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants operationChecked operation_checked execute_live_before)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)
open Crypto.Keccak256 (byteLength)

private def admitted (i : Instr) : Bool := operationChecked i.op || decide (i = shiftByCL) || decide (i = scaleIndex)

private theorem fragment_form {i : Instr} (checked : admitted i = true) : WrapperForm i := by
  rcases Bool.or_eq_true_iff.mp checked with known | scale
  · rcases Bool.or_eq_true_iff.mp known with localOp | dynamicShift
    · exact .ordinary (.localInstruction (operation_checked localOp))
    · exact .ordinary (.variableShift (of_decide_eq_true dynamicShift))
  · exact .scale (of_decide_eq_true scale)

private theorem fragment_next {s : Cpu} {i : Instr} (checked : admitted i = true) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  rcases Bool.or_eq_true_iff.mp checked with known | scale
  · rcases Bool.or_eq_true_iff.mp known with localOp | dynamicShift
    · exact (operation_checked localOp).next_pc live after linear
    · cases of_decide_eq_true dynamicShift
      exact (shift_data s live).2.1
  · cases of_decide_eq_true scale
    change (step scaleIndex s).rip = _
    simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q]

def checkedFragment (off : Nat) : List Instr → Bool
  | [] => true
  | i :: tail =>
    decide (decodeAt decodeChunk x86Instructions off = some i ∧ off + i.len ≤ byteLength x86Instructions ∧ off < 2 ^ 64) &&
      admitted i && (tail.isEmpty || Crypto.X86_64.linear i) && checkedFragment (off + i.len) tail

theorem WrapperReplay.keeps_code {base address : Val} {a : Authority} {s t : Cpu} {events : List Crypto.X86_64.Event}
    (run : WrapperReplay base a s events t) {bytes : List (Array UInt8)}
    (rights : CodeAuthority bytes address a) (loadedImage : loaded bytes address s) : loaded bytes address t := by
  intro j valid
  have forbidden := rights.separate _ (rights.code j valid).2
  unfold loaded at loadedImage
  exact (congrArg UInt8.ofBitVec (run.keeps_unwritable _ forbidden)).trans (loadedImage j valid)

open Crypto.X25519.Mul.X86_64 (publicEvents)

set_option maxRecDepth 15000 in
theorem replay_fragment_events {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkedFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded x86Instructions base s)
    (rights : CodeAuthority x86Instructions base a) (grants : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    WrapperReplay base a s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkedFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨fetched, shape⟩, straight⟩, remaining⟩ := checked
    obtain ⟨⟨data, reads, permitted⟩, later⟩ := grants
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
      rintro _ ⟨j, bound, rfl⟩
      change j < i.len at bound
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.code _ (by omega)
    have entry : PermittedAccesses a s i data := ⟨fetchGranted, permitted⟩
    have stepLive := execute_live_before _ _ live
    have form := fragment_form shape
    have found := fetch_loaded code pc fetched.2.2 fetched.1
    have localStep : WrapperReplay base a s [(s.rip, i, data)] (step i s) :=
      .step stepLive found form reads entry (.nil _)
    have current : Crypto.Poly1305.X86_64.localAccesses s i = some data := reads
    cases tail with
    | nil =>
      simpa only [publicEvents, current, Option.getD_some] using localStep
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPc := fragment_next shape stepLive nextLive (by simpa using straight)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPc
      have rest := ih remaining nextPc (localStep.keeps_code rights code) later live
      simpa only [publicEvents, current, Option.getD_some] using WrapperReplay.step stepLive found form reads entry rest

theorem replay_fragment {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkedFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded x86Instructions base s)
    (rights : CodeAuthority x86Instructions base a) (grants : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, WrapperReplay base a s events (execute ops s) :=
  ⟨publicEvents ops s, replay_fragment_events checked pc code rights grants live⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 7000000 in
theorem entry_exit_spans :
    checkedFragment 0 capture = true ∧ checkedFragment 89 (movingCopy 6) = true ∧
    checkedFragment 224 examine = true ∧ checkedFragment 494 examine = true ∧
    checkedFragment 640 (returnCode 824#64 7) = true := by decide +kernel

end Crypto.BlsFpPow.X86_64
