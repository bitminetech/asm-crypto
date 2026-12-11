import Proofs.Ed25519FePow.X86FreshRoundFrame

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X25519.Add (FieldElement)
open Crypto.X86_64 (savedReg)

def accumulator (s : Cpu) := fieldAt s (s.regs.get .rsp + 32#64)
def original (s : Cpu) := fieldAt s (s.regs.get .rsp)
def squared (s : Cpu) := fieldAt s (s.regs.get .rsp + 64#64)
def afterProbe (s : Cpu) := powerProbe (mulOutput true s)
def joined (base : Val) (s : Cpu) :=
  if (afterProbe s).rip = base + 138#64 then step powerProductJoin (mulOutput false (afterProbe s))
  else squareCopy (afterProbe s)
def round (base : Val) (s : Cpu) := execute powerLatchCode (joined base s)

structure RoundStart {base : Val} (c : Call base) (i : Fin 255) (s : Cpu) : Prop where
  pc : s.rip = base + 96#64
  stack : s.regs.get .rsp = localStack c.cpu
  live : s.ms = none
  wrapper : loaded instructions base s
  multiplier : loaded childInstructions (multiplierArea base).base s
  exponentAddress : s.regs.get .r13 = (exponentArea c.cpu).base
  counter : s.regs.get .r12 = BitVec.ofNat 64 i.val
  exponent : ∀ j : Fin 4, s.mem.readSize .q ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * j.val)) =
    exponentWord (exponentValue c.cpu) j.val

structure RoundPreserved (s : Cpu) (p : Val) : Prop where
  scratch : 80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat
  acc : 32 ≤ (p - (s.regs.get .rsp + 32#64)).toNat
  square : 32 ≤ (p - (s.regs.get .rsp + 64#64)).toNat

structure Joined (base : Val) (i : Fin 255) (e : Nat) (s t : Cpu) : Prop where
  pc : t.rip = base + 198#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  counter : t.regs.get .r12 = BitVec.ofNat 64 i.val
  table : t.regs.get .r13 = s.regs.get .r13
  output : t.regs.get .rbx = s.regs.get .rbx
  value : accumulator t =
    let sq := Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s)
    if e.testBit i.val then Crypto.Ed25519.FeMul.reference sq (original s) else sq
  kept : ∀ p, RoundPreserved s p → t.mem.read p = s.mem.read p

private theorem delta (a b : Val) : a - (b - 80#64) = a - b + 80#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]

theorem preserved_original (s : Cpu) (i : Fin 32) :
    RoundPreserved s (s.regs.get .rsp + BitVec.ofNat 64 i.val) := by
  have small := i.isLt
  have bound : i.val < 2^64 := by omega
  have word : (BitVec.ofNat 64 i.val).toNat = i.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have offset (x : Val) : s.regs.get .rsp + BitVec.ofNat 64 i.val - (s.regs.get .rsp + x) =
      BitVec.ofNat 64 i.val - x := Crypto.ARM64.Imported.bv_add_sub_add_left _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [delta, BitVec.add_comm (s.regs.get .rsp), BitVec.add_sub_cancel]
    change 80 ≤ (BitVec.ofNat 64 i.val + BitVec.ofNat 64 80).toNat
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [offset, BitVec.toNat_sub, word]
    change 32 ≤ (2^64 - 32 + i.val) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [offset, BitVec.toNat_sub, word]
    change 32 ≤ (2^64 - 64 + i.val) % 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pcProbe {base : Val} {s t : Cpu} {i : Fin 255} {e : Nat}
    (pc : s.rip = base + 116#64)
    (test : t.rip = s.rip + (if e.testBit i.val then 22#64 else 42#64)) :
    t.rip = base + (if e.testBit i.val then 138#64 else 158#64) := by
  rw [test, pc, BitVec.add_assoc]
  cases e.testBit i.val <;> rfl

private theorem differentBranch (base : Val) : base + 158#64 ≠ base + 138#64 := by bv_omega

attribute [local irreducible] mulOutput

set_option maxHeartbeats 1800000 in
theorem run_joined {base : Val} {c : Call base} {i : Fin 255} {s : Cpu} (start : RoundStart c i s) :
    Path base c.auth s (joined base s) ∧ Joined base i (exponentValue c.cpu) s (joined base s) := by
  let e := exponentValue c.cpu
  let sq := mulOutput true s
  let p := afterProbe s
  have ready : ChildSite c true s := ⟨start.pc, start.stack, start.live, start.wrapper⟩
  have first := ready.child_path start.multiplier
  have fx := ready.result start.multiplier
  have squarePC : sq.rip = base + 116#64 := fx.pc
  have exponentAddress : sq.regs.get .r13 = (exponentArea c.cpu).base :=
    (fx.saved ⟨3, by decide⟩).trans start.exponentAddress
  have count : sq.regs.get .r12 = BitVec.ofNat 64 i.val := (fx.saved ⟨2, by decide⟩).trans start.counter
  have out : sq.regs.get .rbx = s.regs.get .rbx := fx.saved ⟨0, by decide⟩
  -- The round needs only a read of the selected public exponent limb.
  let j : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  have selectedWord : sq.mem.readSize .q (powerLimbAddress sq i.val) = exponentWord e (i.val / 64) := by
    rw [powerLimbAddress, exponentAddress]
    refine (Mem.readN_congr _ _ _ 8 (fun k valid => ?_)).trans (start.exponent j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have source : (exponentArea c.cpu).Contains
        ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * (i.val / 64) + k)) :=
      Crypto.ARM64.Imported.caller_region_contains_offset _ c.exponentValid _
        (by change 8 * (i.val / 64) + k < 32; have := i.isLt; omega)
    obtain ⟨events, replay⟩ := first
    apply replay.keeps_unwritable
    intro write
    have own := c.permissions.write _ write
    rcases own with stack | output
    · exact c.stackExponent _ ⟨stack, source⟩
    · exact c.outputExponent _ ⟨output, source⟩
  have code := first.keepsCode c.wrapperCode start.wrapper
  have target : canonical (sq.rip + 42#64) = true := by
    rw [squarePC, BitVec.add_assoc]
    exact c.wrapCanonical 158 (by decide +kernel)
  obtain ⟨branch, awake, unchanged⟩ := probe_effect sq i e fx.live count selectedWord target
  have branchPC : p.rip = base + (if e.testBit i.val then 138#64 else 158#64) := pcProbe squarePC branch
  have frame := probe_frame sq fx.live target (powerProbeLoad_effect sq i fx.live count).1
  have sameStack : p.regs.get .rsp = s.regs.get .rsp := (frame.regs .rsp (by decide) (by decide)).trans fx.stack
  have sameCounter : p.regs.get .r12 = BitVec.ofNat 64 i.val :=
    (frame.regs .r12 (by decide) (by decide)).trans count
  have sameTable : p.regs.get .r13 = s.regs.get .r13 :=
    (frame.regs .r13 (by decide) (by decide)).trans (fx.saved ⟨3, by decide⟩)
  have sameOut : p.regs.get .rbx = s.regs.get .rbx := (frame.regs .rbx (by decide) (by decide)).trans out
  have path := first.trans (probe_path c sq i e squarePC fx.live code count exponentAddress selectedWord)
  have squareValue : squared p = Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s) := by
    have value := fx.result
    change fieldAt sq (s.regs.get .rsp + 64#64) = _ at value
    unfold squared
    rw [sameStack]
    refine (field_eq_of_bytes p sq _ (fun k => ?_)).trans value
    change (powerProbe sq).mem.read _ = _
    rw [unchanged]
  have keeps (loc : Val) (elsewhere : RoundPreserved s loc) : p.mem.read loc = s.mem.read loc := by
    change (powerProbe sq).mem.read loc = _
    rw [unchanged]
    exact fx.frame loc elsewhere.scratch elsewhere.square
  have inputSame : original p = original s := by
    unfold original
    rw [sameStack]
    exact field_eq_of_bytes p s _ (fun k => keeps _ (preserved_original s k))
  have stillWrapper := path.keepsCode c.wrapperCode start.wrapper
  have stillMultiplier := path.keepsCode c.multiplierCode start.multiplier
  cases bit : e.testBit i.val with
  | false =>
    have atCopy : p.rip = base + 158#64 := by simpa only [bit, if_false, Bool.false_eq_true] using branchPC
    have chosen : joined base s = squareCopy p := by
      unfold joined
      change (if p.rip = base + 138#64 then _ else squareCopy p) = _
      rw [atCopy, if_neg (differentBranch base)]
    have leaf := squareCopy_path c p atCopy awake stillWrapper (sameStack.trans start.stack)
    have fac := squareCopy_effect p awake
    rw [chosen]
    have stack : (squareCopy p).regs.get .rsp = p.regs.get .rsp := by
      rw [fac.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    refine ⟨path.trans leaf, ⟨?_, fac.2.2.2, stack.trans sameStack, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [fac.2.2.1, atCopy, BitVec.add_assoc]
      rfl
    · rw [fac.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)]
      exact sameCounter
    · rw [fac.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r13)]
      exact sameTable
    · rw [fac.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]
      exact sameOut
    · have stepValue : accumulator (squareCopy p) = squared p := by
        unfold accumulator squared
        rw [stack]
        exact squareCopy_result p awake
      change accumulator (squareCopy p) = (if e.testBit i.val then _ else _)
      rw [bit]
      exact stepValue.trans squareValue
    · intro address away
      exact (squareCopy_outside p awake address (by rw [sameStack]; exact away.acc)).trans (keeps address away)
  | true =>
    have atProduct : p.rip = base + 138#64 := by simpa only [bit, if_true] using branchPC
    have place : ChildSite c false p := ⟨atProduct, sameStack.trans start.stack, awake, stillWrapper⟩
    let prod := mulOutput false p
    let endProd := step powerProductJoin prod
    have chosen : joined base s = endProd := by
      unfold joined
      change (if p.rip = base + 138#64 then endProd else _) = _
      rw [if_pos atProduct]
    have f := place.result stillMultiplier
    have child := place.child_path stillMultiplier
    have full := path.trans child
    have postText := full.keepsCode c.wrapperCode start.wrapper
    have atJoin : prod.rip = base + 156#64 := f.pc
    have jumpTarget : canonical (prod.rip + 42#64) = true := by
      rw [atJoin, BitVec.add_assoc]
      exact c.wrapCanonical 198 (by decide +kernel)
    have jump := productJoin_effect prod f.live jumpTarget
    have endEq : endProd = _ := jump
    have run := productJoin_path c prod atJoin f.live postText
    rw [chosen]
    refine ⟨full.trans run, ?_⟩
    rw [endEq]
    refine ⟨?_, f.live, f.stack.trans sameStack, ?_, ?_, ?_, ?_, ?_⟩
    · rw [atJoin, BitVec.add_assoc]
      rfl
    · exact (f.saved ⟨2, by decide⟩).trans sameCounter
    · exact (f.saved ⟨3, by decide⟩).trans sameTable
    · exact (f.saved ⟨0, by decide⟩).trans sameOut
    · unfold accumulator
      simp only
      rw [f.stack]
      have effect := f.result
      change fieldAt prod (p.regs.get .rsp + 32#64) =
        Crypto.Ed25519.FeMul.reference (squared p) (fieldAt p (p.regs.get .rsp + 0#64)) at effect
      rw [BitVec.add_zero] at effect
      change fieldAt prod (p.regs.get .rsp + 32#64) = Crypto.Ed25519.FeMul.reference (squared p) (original p) at effect
      rw [squareValue, inputSame] at effect
      change fieldAt prod (p.regs.get .rsp + 32#64) = (if e.testBit i.val then _ else _)
      rw [bit]
      exact effect
    · intro address away
      exact (f.frame address (by rw [sameStack]; exact away.scratch)
        (by rw [sameStack]; exact away.acc)).trans (keeps address away)

end Crypto.Ed25519.FePow.X86_64
