import Proofs.BlsG2Uncompress.X86SelectY

set_option maxRecDepth 25000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants wrapper_replay_image)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable {wa wb : Authority}

variable {hi lo : FieldElement}

structure FiniteRoom (fast : Bool) (base : Val) (ra wa : Authority) (a : Cpu) : Prop where
  parse : ParseInputs fast base ra a
  power : PowerRoom fast base ra a
  add : AddInputs fast base ra a
  root : RootInputs fast base ra a
  sign : SignInputs fast base ra a
  project : ZRoom base ra a
  copy : CopyRoom fast base ra wa a
  readSign : ReadSign wa a
  negate : NegInputs fast base wa a
  reject : ReturnRoom ra a
  accept : ReturnRoom wa a
  success : X86.canonical (base + 0x5ac#64) = true

def rootLimit (fast : Bool) := powerLimit fast + 4 + BlsFp2AddStandard.X86_64.stepCount +
  4 + BlsFp2Sqrt.X86_64.instructionBound + 2

def finiteLimit (fast : Bool) := 20076 + rootLimit fast + 4 + signLimit fast + 28 + 146 + 5 + 101 + 9

theorem through_root (pair : HeaderPair fast base ra rb a b)
    (l : FiniteRoom fast base ra wa a) (r : FiniteRoom fast base rb wb b)
    (head : FiniteHeader a) (same : a.regs.get .rbx = b.regs.get .rbx)
    (highOk : coefficient true a = some hi) (lowOk : coefficient false a = some lo) :
    ∃ e u v, e.length ≤ rootLimit fast ∧ RootBranch fast base ra a e u ⟨lo,hi⟩ ∧
      RootBranch fast base rb b e v ⟨lo,hi⟩ := by
  obtain ⟨_, _, _, n, p, q, x, y⟩ := power_paired pair l.parse r.parse l.power r.power head same highOk lowOk
  obtain ⟨_, _, _, m, f, g⟩ := radicand_paired p q l.add r.add pair.cursor.stack x y
  obtain ⟨_, _, _, k, first, second⟩ := root_paired f g l.root r.root pair.cursor.stack
  obtain ⟨_, _, _, j, one, two⟩ := branch_paired pair first second
  refine ⟨_, _, _, ?_, one, two⟩
  unfold rootLimit
  omega

theorem solved_valid (ok : solve x = some y) : BlsG2Neg.ValidCoordinate (packed y) := by
  unfold solve BlsFp2Sqrt.reference at ok
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [packed_eq]
  exact coordinate_valid r

theorem accept_root (pair : HeaderPair fast base ra rb a b)
    (l : FiniteRoom fast base ra wa a) (r : FiniteRoom fast base rb wb b)
    (head : FiniteHeader a) (highOk : coefficient true a = some hi) (lowOk : coefficient false a = some lo)
    (len : ev.length ≤ rootLimit fast)
    (p : RootBranch fast base ra a ev s ⟨lo,hi⟩) (q : RootBranch fast base rb b ev t ⟨lo,hi⟩)
    (ok : solve ⟨lo,hi⟩ = some y) :
    ∃ e u v, LinkedReplay (completedFamily fast base) wa a e u ∧
      LinkedReplay (completedFamily fast base) wb b e v ∧ e.length ≤ finiteLimit fast ∧ Accepted a u ∧ Accepted b v := by
  obtain ⟨_, _, _, n, sa, sb⟩ := sign_paired p q l.sign r.sign pair.cursor.stack ok
  obtain ⟨_, _, _, m, pa, pb⟩ := z_paired pair sa sb l.project r.project
  obtain ⟨_, _, _, j, ca, cb⟩ := publish_paired pair pa pb l.copy r.copy
  obtain ⟨_, _, _, k, da, db⟩ := decision_paired pair ca cb l.copy r.copy l.success l.readSign r.readSign
  obtain ⟨_, _, _, i, fa, fb⟩ := select_paired pair da db l.negate r.negate (solved_valid ok)
  have expected : reference (inputBytes a) = some (selected a ⟨lo,hi⟩ (packed y)) := by
    rw [head.after_parse highOk lowOk, ok]
    rfl
  obtain ⟨_, _, _, one, two, count, x, z⟩ := accept_paired pair fa fb l.copy.code r.copy.code l.accept r.accept expected
  refine ⟨_, _, _, one, two, ?_, x, z⟩
  unfold finiteLimit
  omega

def FiniteReject (fast : Bool) (base : Val) (ra rb : Authority) (a b : Cpu) : Prop :=
  ∃ e u v, LinkedReplay (completedFamily fast base) ra a e u ∧
    LinkedReplay (completedFamily fast base) rb b e v ∧ e.length ≤ finiteLimit fast ∧ Failed a u ∧ Failed b v

theorem finite_paired (pair : HeaderPair fast base ra rb a b)
    (l : FiniteRoom fast base ra wa a) (r : FiniteRoom fast base rb wb b)
    (head : FiniteHeader a) (same : a.regs.get .rbx = b.regs.get .rbx) :
    FiniteReject fast base ra rb a b ∨
      ∃ e u v, LinkedReplay (completedFamily fast base) wa a e u ∧
        LinkedReplay (completedFamily fast base) wb b e v ∧ e.length ≤ finiteLimit fast ∧ Accepted a u ∧ Accepted b v := by
  by_cases failed : coefficient true a = none ∨ coefficient false a = none
  · obtain ⟨_, _, _, p, q, len, x, y⟩ := malformed_paired pair l.parse r.parse l.reject r.reject head same failed
    left
    refine ⟨_, _, _, (((p.power.sumLeft _).sumLeft _).sumLeft _).sumLeft _,
      (((q.power.sumLeft _).sumLeft _).sumLeft _).sumLeft _, ?_, x, y⟩
    unfold finiteLimit
    omega
  obtain ⟨hi, highOk⟩ := Option.ne_none_iff_exists'.mp (fun bad => failed (.inl bad))
  obtain ⟨lo, lowOk⟩ := Option.ne_none_iff_exists'.mp (fun bad => failed (.inr bad))
  obtain ⟨_, _, _, len, p, q⟩ := through_root pair l r head same highOk lowOk
  cases result : solve ⟨lo,hi⟩ with
  | none =>
    obtain ⟨_, _, _, x, y, n, f, g⟩ := reject_root pair l.reject r.reject head highOk lowOk p q result
    left
    refine ⟨_, _, _, (x.sumLeft _).sumLeft _, (y.sumLeft _).sumLeft _, ?_, f, g⟩
    unfold finiteLimit
    omega
  | some y => exact .inr (accept_root pair l r head highOk lowOk len p q result)

#print axioms through_root
#print axioms solved_valid
#print axioms accept_root
#print axioms finite_paired

end Crypto.BlsG2Uncompress.X86_64
