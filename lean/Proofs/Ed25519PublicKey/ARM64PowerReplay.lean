import Proofs.Ed25519PublicKey.ARM64PowerProbe
import Proofs.Ed25519PublicKey.ARM64FieldImages
import Proofs.Ed25519PublicKey.ARM64LinkedBranch

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

def PowerPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (powerProgram base) s code events out ∧ code.all localInstruction = true

theorem PowerPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (decoded : checkStraightLine powerProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (powerProgram base).CodeLoaded s.mem)
    (ready : (runDecoded code s).status = .Running) : PowerPath base s (runDecoded code s) := by
  obtain ⟨ev, ran⟩ := fragment_replay decoded pc loaded ready
  exact ⟨code, ev, ran, checkStraightLine_permitted decoded⟩

theorem PowerPath.trans {base : Word} {s mid out : Arm64.State}
    (first : PowerPath base s mid) (last : PowerPath base mid out) : PowerPath base s out := by
  obtain ⟨a, e, left, aa⟩ := first
  obtain ⟨b, f, right, ba⟩ := last
  exact ⟨a ++ b, e ++ f, left.append right, by simp [aa, ba]⟩

theorem PowerPath.keepCode {base : Word} {s out : Arm64.State}
    (path : PowerPath base s out) (code : (powerProgram base).CodeLoaded s.mem) :
    (powerProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, forms⟩ := path
  exact ran.keeps_code forms code

def squareSite (s : Arm64.State) := runDecoded powerSquareArgs s
def squareEntry (s : Arm64.State) := linkedBranch (squareSite s) (320#64 - 84#64)
def squared (s : Arm64.State) := runDecoded (fieldOperations .mul) (squareEntry s)
def productSite (s : Arm64.State) := runDecoded powerProductArgs (powerChosen (squared s))
def productEntry (s : Arm64.State) := linkedBranch (productSite s) (320#64 - 116#64)
def multiplied (s : Arm64.State) := runDecoded (fieldOperations .mul) (productEntry s)
def powerRoundSelected (base : Word) (s : Arm64.State) :=
  if (powerChosen (squared s)).pc = base + 104#64 then multiplied s else powerChosen (squared s)
def powerRound (base : Word) (s : Arm64.State) := runDecoded powerLatch (powerRoundSelected base s)

structure PowerProductPlacement (base : Word) (s : Arm64.State) : Prop where
  text : (powerProgram base).CodeLoaded (powerChosen (squared s)).mem
  site : (productSite s).pc = base + 116#64
  siteLive : (productSite s).status = .Running
  field : FieldAccess .mul (productEntry s)
  fieldText : (fieldProgram .mul (base + 320#64)).CodeLoaded (productEntry s).mem

structure PowerRoundPlacement (base : Word) (s : Arm64.State) (index : Fin 255) : Prop where
  start : s.pc = base + 72#64
  text : (powerProgram base).CodeLoaded s.mem
  squarePC : (squareSite s).pc = base + 84#64
  squareLive : (squareSite s).status = .Running
  square : FieldAccess .mul (squareEntry s)
  squareText : (fieldProgram .mul (base + 320#64)).CodeLoaded (squareEntry s).mem
  squaredPC : (squared s).pc = base + 88#64
  squaredText : (powerProgram base).CodeLoaded (squared s).mem
  squaredLive : (squared s).status = .Running
  probe : PowerProbeInput (squared s) index
  product : (powerChosen (squared s)).pc = base + 104#64 → PowerProductPlacement base s
  latch : (powerRoundSelected base s).pc = base + 120#64
  latchText : (powerProgram base).CodeLoaded (powerRoundSelected base s).mem
  awake : (powerRound base s).status = .Running

def PowerMulPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ events, Replay (fieldProgram .mul (base + 320#64)) s (fieldOperations .mul) events out

structure PowerRoundExecution (base : Word) (s : Arm64.State) : Prop where
  preSquare : PowerPath base s (squareSite s)
  squareLink : BranchPath powerProgram base (squareSite s) (320#64 - 84#64)
  square : PowerMulPath base (squareEntry s) (squared s)
  probe : PowerProbeExecution base (squared s)
  product : (powerChosen (squared s)).pc = base + 104#64 →
    PowerPath base (powerChosen (squared s)) (productSite s) ∧
    BranchPath powerProgram base (productSite s) (320#64 - 116#64) ∧
    PowerMulPath base (productEntry s) (multiplied s)
  latch : PowerPath base (powerRoundSelected base s) (powerRound base s)

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerRound_replays (base : Word) (s : Arm64.State) (i : Fin 255) (ready : PowerRoundPlacement base s i) :
    PowerRoundExecution base s := by
  have front := PowerPath.fragment power_decodes.2.2.1 ready.start ready.text ready.squareLive
  have link := linkedBranch_replays Ed25519PublicKeyImage.ARM64.fe_pow base (squareSite s) 84 (320#64 - 84#64)
    (by decide) power_decodes.2.2.2.1 ready.squarePC (front.keepCode ready.text) ready.squareLive
  have sq := linkedBranch_effect (squareSite s) (320#64 - 84#64)
  have squarePC : (squareEntry s).pc = base + 320#64 := by
    rw [show (squareEntry s).pc = _ from sq.target, ready.squarePC, BitVec.add_assoc]
    rfl
  have square := field_replays .mul (base + 320#64) (squareEntry s) ready.square squarePC
    (sq.status.trans ready.squareLive) ready.squareText
  have probe := powerProbe_replays base (squared s) i ready.probe ready.squaredPC ready.squaredText ready.squaredLive
  refine ⟨front, link, square, probe, ?_, ?_⟩
  · intro condition
    have inv := ready.product condition
    have prep := PowerPath.fragment power_decodes.2.2.2.2.2.1 condition inv.text inv.siteLive
    have call := linkedBranch_replays Ed25519PublicKeyImage.ARM64.fe_pow base (productSite s) 116 (320#64 - 116#64)
      (by decide) power_decodes.2.2.2.2.2.2.1 inv.site (prep.keepCode inv.text) inv.siteLive
    have view := linkedBranch_effect (productSite s) (320#64 - 116#64)
    have enterPC : (productEntry s).pc = base + 320#64 := by
      rw [show (productEntry s).pc = _ from view.target, inv.site, BitVec.add_assoc]
      rfl
    exact ⟨prep, call, field_replays .mul (base + 320#64) (productEntry s) inv.field enterPC
      (view.status.trans inv.siteLive) inv.fieldText⟩
  · exact PowerPath.fragment power_decodes.2.2.2.2.2.2.2.1 ready.latch ready.latchText ready.awake

theorem powerRound_takesProduct (base : Word) (s : Arm64.State) (i : Fin 255)
    (ready : PowerRoundPlacement base s i) :
    (powerChosen (squared s)).pc = base + 104#64 ↔ Crypto.X25519.Invert.exponent.testBit i.val = true := by
  rw [(powerChosen_effect (squared s) i ready.probe).1, ready.squaredPC]
  cases Crypto.X25519.Invert.exponent.testBit i.val
  · simp only [Bool.false_eq_true, if_false, BitVec.add_assoc]
    rw [BitVec.add_right_inj]
    decide
  · simp only [if_true, BitVec.add_assoc]
    exact iff_true_intro rfl

end Crypto.Ed25519.PublicKey.ARM64
