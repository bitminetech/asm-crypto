import Proofs.BlsG1Uncompress.X86CallerScheduledSuccess
import Proofs.BlsG1Uncompress.X86CallerFiniteReference
import Proofs.BlsG1Uncompress.X86CallerNegateResult

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsG1Uncompress.ARM64 (imageLiteralWords)

def finalRoot (s : Cpu) (n : Nat) : Nat := if callerWantsRoot s n then n else negatedRoot n

private theorem finite_point_chosen (input x : Crypto.BlsFpNeg.FieldElement) (n : Nat) (sign : Val)
    (same : sign = BitVec.ofNat 64 (decide (input[0] &&& 0x20 ≠ 0)).toNat)
    (bound : n < modulus) :
    RISCV64.finitePoint input x n =
      ⟨x, toLE 48 (if sign = Crypto.BlsFpSignBit.reference (toLE 48 n) then n else negatedRoot n),
        (imageLiteralWords .one).bytes⟩ := by
  have one : (imageLiteralWords .one).bytes = toLE 48 (2 ^ 384 % modulus) := by decide +kernel
  have bounded : ofLE (toLE 48 n) < modulus := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt (bound.trans
      (by decide +kernel : modulus < 256 ^ 48))]
    exact bound
  unfold RISCV64.finitePoint
  dsimp only
  rw [one]
  by_cases selected : sign = Crypto.BlsFpSignBit.reference (toLE 48 n)
  · have forward := selected.symm.trans same
    simp only [if_pos selected, if_pos forward]
  · rw [← same, if_neg selected, if_neg (Ne.symm selected)]
    rw [negatedRoot, Crypto.BlsFpNeg.ethlib_agreement _ bounded]


theorem caller_finite_final_reference {fast : Bool} {base : Val} {rights : Authority} {s out : Cpu} {n : Nat}
    (res : CallerResources fast base rights s)
    (compressed : (callerHeaderState s).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState s).regs.get .r12 &&& 64#64 = 0#64)
    (valid : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded s) < modulus)
    (root : callerRoot s = some n)
    (facts : CallerFiniteFacts s out (callerX s) (finalRoot s n)) :
    Crypto.BlsG1Uncompress.reference (callerEncoded s) = some (callerPoint s out) := by
  rw [caller_finite_success_reference res compressed finite valid root]
  have chosen := finite_point_chosen (callerEncoded s) (toLE 48 (callerX s)) n
    (((callerHeaderState s).regs.get .r12 >>> (5 : Nat)) &&& 1#64)
    (caller_requested_sign res) (caller_root_bound root)
  rw [chosen]
  unfold callerPoint
  rw [facts.xBytes, facts.yBytes, facts.zBytes]
  rfl

theorem caller_finite_success_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu} {n : Nat}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (outputEq : a.regs.get .rsi = b.regs.get .rsi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (valid : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < modulus)
    (root : callerRoot a = some n)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ es x y, ScheduledSuccess fast base ra a envA es x ∧ ScheduledSuccess fast base rb b envB es y ∧ es.length ≤ 572904 := by
  have publicHeader : (callerHeaderState a).regs.get .r12 = (callerHeaderState b).regs.get .r12 := by
    rw [caller_header_word left, caller_header_word right, header]
  have wants : callerWantsRoot a n ↔ callerWantsRoot b n := by unfold callerWantsRoot; rw [publicHeader]
  have nB : callerRoot b = some n := (caller_root_eq encoded).symm.trans root
  have validB : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded b) < modulus := by
    rw [show maskedCallerEncoded b = maskedCallerEncoded a by unfold maskedCallerEncoded; rw [encoded]]
    exact valid
  obtain ⟨s, t, _, pa, pb, fa, fb, signCount⟩ :=
    caller_signed_root_paired left right stackEq inputEq header encoded compressed finite valid root
  obtain ⟨_, aa, ab, xa, xb, selectCount⟩ := caller_select_root_paired left right stackEq publicHeader pa pb fa fb
  have endState : ∃ es x y,
      Crypto.X86_64.Linked.LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a es x ∧
      Crypto.X86_64.Linked.LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b es y ∧
      CallerSelectedRoot base true a x (finalRoot a n) ∧ CallerSelectedRoot base true b y (finalRoot b n) ∧ es.length ≤ 572804 := by
    by_cases select : callerWantsRoot a n
    · have choice : decide (callerWantsRoot a n) = true := decide_eq_true select
      change CallerSelectedRoot base (decide (callerWantsRoot a n)) a _ n at xa
      change CallerSelectedRoot base (decide (callerWantsRoot a n)) b _ n at xb
      rw [choice] at xa xb
      refine ⟨_, _, _, aa, ab, ?_, ?_, by omega⟩
      · simpa only [finalRoot, if_pos select] using xa
      · simpa only [finalRoot, if_pos (wants.mp select)] using xb
    · have choice : decide (callerWantsRoot a n) = false := decide_eq_false select
      change CallerSelectedRoot base (decide (callerWantsRoot a n)) a _ n at xa
      change CallerSelectedRoot base (decide (callerWantsRoot a n)) b _ n at xb
      rw [choice] at xa xb
      obtain ⟨x, y, es, ya, yb, fa, fb, count⟩ := caller_negate_root_paired left right stackEq aa ab xa xb (caller_root_bound root)
      exact ⟨es, x, y, ya, yb, by simpa only [finalRoot, if_neg select] using fa,
        by simpa only [finalRoot, if_neg (fun h => select (wants.mpr h))] using fb, by omega⟩
  obtain ⟨_, x, y, ca, cb, ya, yb, selectedCount⟩ := endState
  have sameY : finalRoot a n = finalRoot b n := by
    by_cases sel : callerWantsRoot a n
    · rw [finalRoot, finalRoot, if_pos sel, if_pos (wants.mp sel)]
    · rw [finalRoot, finalRoot, if_neg sel, if_neg (fun h => sel (wants.mpr h))]
  have yb' : CallerSelectedRoot base true b y (finalRoot a n) := sameY.symm ▸ yb
  obtain ⟨_, ra', rb', ma, mb, finishCount⟩ := caller_finite_finish_paired left right stackEq outputEq ca cb ya yb'
  have mb' : CallerFiniteFacts b (finiteReturned y) (callerX b) (finalRoot b n) := sameY ▸ mb
  have referenceA := caller_finite_final_reference left compressed finite valid root ma
  have referenceB := caller_finite_final_reference right (publicHeader ▸ compressed) (publicHeader ▸ finite) validB nB mb'
  obtain ⟨endA, successA⟩ := schedule_success left ra' envA ma.abi ma.status referenceA
  obtain ⟨endB, successB⟩ := schedule_success right rb' envB mb.abi mb.status referenceB
  exact ⟨_, endA, endB, successA, successB, by omega⟩

end Crypto.BlsG1Uncompress.X86_64

