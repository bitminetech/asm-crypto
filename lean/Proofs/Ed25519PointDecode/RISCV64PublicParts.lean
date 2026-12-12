import Proofs.Ed25519PointDecode.RISCV64ChildTrace
import Proofs.Ed25519PointDecode.RISCV64FieldTests
import Proofs.Ed25519PointDecode.RISCV64Initialize
import Proofs.Ed25519PointDecode.RISCV64Output
import Proofs.Ed25519PointDecode.FieldCalls

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64
  (Op execute scalar callerEnter callerLeave PublicFlow publicPath public_path observations)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

inductive Control where
  | entry | words | top | low | initialize | selectDirect | first | second | selectCorrected
  | nonzero | negativeZero | parity | output | success | reject | leave
  deriving DecidableEq

def Control.code : Control → List Op
  | .entry => callerEnter 352 ++ readInput ++ writeOrdinate
  | .words => rangeWords
  | .top => rangeTop
  | .low => rangeLow
  | .initialize => initConstants
  | .selectDirect => selectRoot 32
  | .first => firstCheck
  | .second => secondCheck
  | .selectCorrected => selectRoot 160
  | .nonzero => checkNonzero
  | .negativeZero => checkNegativeZero
  | .parity => checkParity
  | .output => outputCoordinates
  | .success => successEdge
  | .reject => rejectStatus :: callerLeave 352
  | .leave => callerLeave 352

def Control.offset : Control → Nat
  | .entry => 0
  | .words => 64
  | .top => 74
  | .low => 82
  | .initialize => 88
  | .selectDirect => 292
  | .first => 296
  | .second => 344
  | .selectCorrected => 408
  | .nonzero => 420
  | .negativeZero => 444
  | .parity => 446
  | .output => 474
  | .success => 552
  | .reject => 556
  | .leave => 558

def Control.uses : Control → List Reg
  | .entry => [2, 10]
  | .output => [2, 8]
  | _ => [2]

private def lastControl : Op → Bool
  | .core (.core (.scalar ⟨.ret, _⟩)) | .core (.core (.scalar ⟨.branch .., _⟩)) => true
  | _ => false

private theorem lastControl_public {op : Op} (isControl : lastControl op = true) {s t : CPU}
    (pc : s.pc = t.pc) : observations [op] s = observations [op] t := by
  cases op with
  | mul | sltu => contradiction
  | core outer =>
    cases outer with
    | addImmediateWord => contradiction
    | core inner =>
      cases inner with
      | jal | sub | lui => contradiction
      | scalar ins =>
        cases ins with
        | mk inst width =>
          cases inst <;> first | contradiction | simp [observations, Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, pc]

private def checked (f : Control) : Bool :=
  (publicPath f.code f.uses).isSome ||
    ((publicPath f.code.dropLast f.uses).isSome && (f.code.getLast?).any lastControl)

private theorem control_checked : ∀ f : Control, checked f = true := by
  intro f
  cases f <;> decide +kernel

theorem Control.trace_public (f : Control) {s t : CPU} (same : PublicFlow f.uses s t) :
    observePolyCode f.code s = observePolyCode f.code t := by
  rw [observations_eq, observations_eq]
  have cert := control_checked f
  simp only [checked, Bool.or_eq_true, Bool.and_eq_true] at cert
  rcases cert with linear | ⟨head, last⟩
  · obtain ⟨_, straight⟩ := Option.isSome_iff_exists.mp linear
    exact (public_path straight same).1
  · cases lastOp : f.code.getLast? with
    | none => simp [lastOp] at last
    | some op =>
      have suffix : f.code.dropLast ++ [op] = f.code := List.dropLast_append_getLast? op (by rw [lastOp]; rfl)
      have control : lastControl op = true := by simpa only [lastOp, Option.any_some] using last
      obtain ⟨_, front⟩ := Option.isSome_iff_exists.mp head
      obtain ⟨observe, endFlow⟩ := public_path front same
      rw [← suffix, observations_append, observations_append, observe, lastControl_public control endFlow.pc]

inductive Part where
  | control (fragment : Control)
  | field (i : Fin candidateStages.size) (selectedOffset : Nat := 32)

def localStack (s : CPU) : Addr := s.reg 2#5 - 464#64

def Control.stack (f : Control) (original : CPU) : Addr :=
  if f = .entry then original.reg 2#5 else localStack original

inductive PublicPart (base : Addr) (original : CPU) : Part → List (List Access) → Prop where
  | control {f : Control} {s : CPU}
      (pc : s.pc = base + BitVec.ofNat 64 f.offset) (sp : s.reg 2#5 = f.stack original)
      (input : f = .entry → s.reg 10#5 = original.reg 10#5)
      (output : f = .output → s.reg 8#5 = original.reg 11#5) :
      PublicPart base original (.control f) (observePolyCode f.code s)
  | field {i : Fin candidateStages.size} {off : Nat} {s : CPU} {events : List (List Access)}
      (run : StageTrace base i s events) (sp : s.reg 2#5 = localStack original)
      (output : i.val = 22 → s.reg 8#5 = original.reg 11#5)
      (chosen : i.val = 19 → s.reg 18#5 = localStack original + BitVec.ofNat 64 off)
      (exponent : let p := execute (stageCode i) s
        (stageAt i).call = .pow → fieldAt p (p.reg 11#5) = exponentBytes) :
      PublicPart base original (.field i off) events

theorem PublicPart.localControl {base : Addr} {original s : CPU} (f : Control)
    (ordinary : f ≠ .entry) (localOnly : f ≠ .output)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset) (sp : s.reg 2#5 = localStack original) :
    PublicPart base original (.control f) (observePolyCode f.code s) :=
  .control pc (by simpa only [Control.stack, if_neg ordinary] using sp)
    (fun h => False.elim (ordinary h)) (fun h => False.elim (localOnly h))

set_option maxRecDepth 16000 in
theorem PublicPart.paired {base : Addr} {s t : CPU} {part : Part} {a b : List (List Access)}
    (one : PublicPart base s part a) (other : PublicPart base t part b)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5)
    (output : s.reg 11#5 = t.reg 11#5) : a = b := by
  have frame := congrArg (· - 464#64) stack
  cases one with
  | @control f x pc sp read write =>
    cases other with
    | control pc' sp' read' write' =>
      have sameStack : f.stack s = f.stack t := by
        unfold Control.stack
        split
        · exact stack
        · exact frame
      apply f.trace_public ⟨pc.trans pc'.symm, ?_⟩
      have spEq := sp.trans (sameStack.trans sp'.symm)
      intro r used
      cases f <;> simp [Control.uses] at used
      all_goals first
        | subst r; exact spEq
        | rcases used with rfl | rfl
          · exact spEq
          · first | exact (read rfl).trans (input.trans (read' rfl).symm)
                  | exact (write rfl).trans (output.trans (write' rfl).symm)
  | field path sp write source exp =>
    cases other with
    | field otherPath sp' write' source' exp' =>
      exact path.paired otherPath (sp.trans (frame.trans sp'.symm))
        (fun h => (write h).trans (output.trans (write' h).symm))
        (fun h => (source h).trans ((congrArg (· + _) frame).trans (source' h).symm))
        (fun h => (exp h).trans (exp' h).symm)

theorem PublicPart.localField {base : Addr} {original s : CPU} {i : Fin candidateStages.size}
    {off : Nat} {events : List (List Access)} (run : StageTrace base i s events)
    (sp : s.reg 2#5 = localStack original) (noOutput : i.val ≠ 22) (noRoot : i.val ≠ 19)
    (noPower : (stageAt i).call ≠ .pow) : PublicPart base original (.field i off) events :=
  .field run sp (fun h => False.elim (noOutput h)) (fun h => False.elim (noRoot h))
    (fun h => False.elim (noPower h))

inductive PublicTrace (base : Addr) (original : CPU) : List Part → List (List Access) → Prop where
  | nil : PublicTrace base original [] []
  | cons {p : Part} {parts : List Part} {front tail : List (List Access)}
      (one : PublicPart base original p front) (rest : PublicTrace base original parts tail) :
      PublicTrace base original (p :: parts) (front ++ tail)

theorem PublicTrace.single {base : Addr} {s : CPU} {p : Part} {events : List (List Access)}
    (step : PublicPart base s p events) : PublicTrace base s [p] events := by
  simpa only [List.append_nil] using PublicTrace.cons step .nil

theorem PublicTrace.append {base : Addr} {s : CPU} {xs ys : List Part} {a b : List (List Access)}
    (first : PublicTrace base s xs a) (second : PublicTrace base s ys b) :
    PublicTrace base s (xs ++ ys) (a ++ b) := by
  induction first with
  | nil => exact second
  | cons first _ ih => simpa only [List.cons_append, List.append_assoc] using PublicTrace.cons first ih

theorem PublicTrace.paired {base : Addr} {s t : CPU} {parts : List Part} {a b : List (List Access)}
    (one : PublicTrace base s parts a) (other : PublicTrace base t parts b)
    (sp : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5)
    (output : s.reg 11#5 = t.reg 11#5) : a = b := by
  induction one generalizing b with
  | nil => cases other; rfl
  | cons first _ ih =>
    cases other with
    | cons second tail => rw [first.paired second sp input output, ih tail]

open Crypto.X25519.Add (Words)

def guardWords (s : CPU) : Words := ⟨s.reg 28#5, s.reg 29#5, s.reg 30#5, s.reg 31#5⟩

def guardParts (w : Words) : List Part :=
  [.control .words] ++
    if w.midLow &&& w.midHigh = 18446744073709551615#64 then
      [.control .top] ++ if w.high = 9223372036854775807#64 then [.control .low] else []
    else []

theorem wordChoice (s : CPU) :
    (execute rangeWords s).pc = s.pc + 10#64 ↔
      (guardWords s).midLow &&& (guardWords s).midHigh = 18446744073709551615#64 := by
  change _ ↔ s.reg 29#5 &&& s.reg 30#5 = _
  rw [(words_effect s).1]
  by_cases hit : s.reg 29#5 &&& s.reg 30#5 = 18446744073709551615#64
  · simp [hit]
  · simp only [hit, ne_eq, not_false_eq_true, if_true, iff_false]
    bv_omega

theorem topChoice (s : CPU) (words : (execute rangeWords s).pc = s.pc + 10#64) :
    (execute rangeTop (execute rangeWords s)).pc = s.pc + 18#64 ↔
      (guardWords s).high = 9223372036854775807#64 := by
  obtain ⟨_, high, _, allOnes, _, _⟩ := words_effect s
  rw [(top_effect _ allOnes).1, words, high]
  change _ ↔ s.reg 31#5 = _
  by_cases hit : s.reg 31#5 = 9223372036854775807#64
  · simp [hit, BitVec.add_assoc]
  · simp only [hit, ne_eq, not_false_eq_true, if_true, iff_false]
    bv_omega

theorem entryObserved {base : Addr} {s : CPU} (pc : s.pc = base) :
    PublicTrace base s [.control .entry]
      (observePolyCode (callerEnter 352 ++ readInput ++ writeOrdinate) s) := by
  exact .single (.control (by simpa only [Control.offset, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using pc)
    rfl (fun _ => rfl) (fun h => nomatch h))

end Crypto.Ed25519.PointDecode.RISCV64
