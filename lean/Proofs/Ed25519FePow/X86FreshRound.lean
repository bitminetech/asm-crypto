import Proofs.Ed25519FePow.X86FreshRoundFrame
import Proofs.Ed25519FePow.X86FreshChildTrace
import Proofs.Ed25519FePow.X86FreshCopyTrace

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X25519.Add (FieldElement)
open Crypto.X86_64 (Event savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def accumulator (s : Cpu) := fieldAt s (s.regs.get .rsp + 32#64)
def original (s : Cpu) := fieldAt s (s.regs.get .rsp)
def squared (s : Cpu) := fieldAt s (s.regs.get .rsp + 64#64)
def afterProbe (s : Cpu) := powerProbe (mulOutput true s)
def joined (base : Val) (s : Cpu) :=
  if (afterProbe s).rip = base + 138#64 then step powerProductJoin (mulOutput false (afterProbe s))
  else squareCopy (afterProbe s)
def round (base : Val) (s : Cpu) := execute powerLatchCode (joined base s)

def joinedEvents (e : Nat) (i : Fin 255) (s : Cpu) : List Event :=
  (publicEvents (childEventCode true) s ++ publicEvents probeCode (mulOutput true s)) ++
    if e.testBit i.val then
      publicEvents (childEventCode false) (afterProbe s) ++
        publicEvents [powerProductJoin] (mulOutput false (afterProbe s))
    else publicEvents powerSquareCopy (afterProbe s)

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

structure ProbeArrival {base : Val} (c : Call base) (i : Fin 255) (s : Cpu) : Prop where
  pc : (afterProbe s).rip = base + (if (exponentValue c.cpu).testBit i.val then 138#64 else 158#64)
  live : (afterProbe s).ms = none
  stack : (afterProbe s).regs.get .rsp = s.regs.get .rsp
  wrapper : loaded instructions base (afterProbe s)
  multiplier : loaded childInstructions (multiplierArea base).base (afterProbe s)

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
theorem run_joined_observed {base : Val} {c : Call base} {i : Fin 255} {s : Cpu} (start : RoundStart c i s) :
    LinkedReplay base c.auth s (joinedEvents (exponentValue c.cpu) i s) (joined base s) ∧
      Joined base i (exponentValue c.cpu) s (joined base s) ∧ ProbeArrival c i s := by
  let e := exponentValue c.cpu
  let sq := mulOutput true s
  let p := afterProbe s
  have ready : ChildSite c true s := ⟨start.pc, start.stack, start.live, start.wrapper⟩
  have first := ready.child_observed start.multiplier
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
    apply first.keeps_unwritable
    intro write
    have own := c.permissions.write _ write
    rcases own with stack | output
    · exact c.stackExponent _ ⟨stack, source⟩
    · exact c.outputExponent _ ⟨output, source⟩
  have code := (show Path base c.auth s sq from ⟨_, first⟩).keepsCode c.wrapperCode start.wrapper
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
  have path := first.append (probe_observed c sq i e squarePC fx.live code count exponentAddress selectedWord)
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
  have stillWrapper := (show Path base c.auth s p from ⟨_, path⟩).keepsCode c.wrapperCode start.wrapper
  have stillMultiplier := (show Path base c.auth s p from ⟨_, path⟩).keepsCode c.multiplierCode start.multiplier
  have arrival : ProbeArrival c i s := ⟨branchPC, awake, sameStack, stillWrapper, stillMultiplier⟩
  suffices result : LinkedReplay base c.auth s (joinedEvents (exponentValue c.cpu) i s) (joined base s) ∧
      Joined base i (exponentValue c.cpu) s (joined base s) from ⟨result.1, result.2, arrival⟩
  cases bit : e.testBit i.val with
  | false =>
    have atCopy : p.rip = base + 158#64 := by simpa only [bit, if_false, Bool.false_eq_true] using branchPC
    have chosen : joined base s = squareCopy p := by
      unfold joined
      change (if p.rip = base + 138#64 then _ else squareCopy p) = _
      rw [atCopy, if_neg (differentBranch base)]
    have leaf := squareCopy_observed c p atCopy awake stillWrapper (sameStack.trans start.stack)
    have fac := squareCopy_effect p awake
    rw [chosen]
    have stack : (squareCopy p).regs.get .rsp = p.regs.get .rsp := by
      rw [fac.2.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    have traced := path.append leaf
    refine ⟨by simpa only [joinedEvents, show (exponentValue c.cpu).testBit i.val = _ from bit, Bool.false_eq_true, if_false] using traced, ⟨?_, fac.2.2.2, stack.trans sameStack, ?_, ?_, ?_, ?_, ?_⟩⟩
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
    have child := place.child_observed stillMultiplier
    have full := path.append child
    have postText := (show Path base c.auth s prod from ⟨_, full⟩).keepsCode c.wrapperCode start.wrapper
    have atJoin : prod.rip = base + 156#64 := f.pc
    have jumpTarget : canonical (prod.rip + 42#64) = true := by
      rw [atJoin, BitVec.add_assoc]
      exact c.wrapCanonical 198 (by decide +kernel)
    have jump := productJoin_effect prod f.live jumpTarget
    have endEq : endProd = _ := jump
    have run := productJoin_observed c prod atJoin f.live postText
    rw [chosen]
    have traced := path.append (child.append run)
    refine ⟨by simpa only [joinedEvents, show (exponentValue c.cpu).testBit i.val = _ from bit, if_true] using traced, ?_⟩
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

theorem run_joined {base : Val} {c : Call base} {i : Fin 255} {s : Cpu} (start : RoundStart c i s) :
    Path base c.auth s (joined base s) ∧ Joined base i (exponentValue c.cpu) s (joined base s) :=
  ⟨⟨_, (run_joined_observed start).1⟩, (run_joined_observed start).2.1⟩

set_option maxHeartbeats 1800000 in
theorem joined_events_eq {base : Val} {c d : Call base} {i : Fin 255} {s t : Cpu}
    (a : RoundStart c i s) (b : RoundStart d i t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (exponentAddress : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : exponentValue c.cpu = exponentValue d.cpu) :
    joinedEvents (exponentValue c.cpu) i s = joinedEvents (exponentValue d.cpu) i t := by
  have xs : ChildSite c true s := ⟨a.pc, a.stack, a.live, a.wrapper⟩
  have ys : ChildSite d true t := ⟨b.pc, b.stack, b.live, b.wrapper⟩
  have xf := xs.result a.multiplier
  have yf := ys.result b.multiplier
  have pa := (run_joined_observed a).2.2
  have pb := (run_joined_observed b).2.2
  have rsp := pa.stack.trans (stack.trans pb.stack.symm)
  have xTable := (xf.saved ⟨3, by decide⟩).trans a.exponentAddress
  have yTable := (yf.saved ⟨3, by decide⟩).trans b.exponentAddress
  have probe := probe_events_eq i xf.live yf.live
    ((xf.saved ⟨2, by decide⟩).trans a.counter) ((yf.saved ⟨2, by decide⟩).trans b.counter)
    (xf.pc.trans yf.pc.symm) (xTable.trans (exponentAddress.trans yTable.symm))
  rw [joinedEvents, joinedEvents, child_events_eq xs ys stack, probe, exponent]
  have paPC := pa.pc
  rw [exponent] at paPC
  cases bit : (exponentValue d.cpu).testBit i.val with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact congrArg _ (square_copy_events_eq ⟨pa.live, pb.live, paPC.trans pb.pc.symm, rsp, rsp⟩)
  | true =>
    simp only [if_true]
    have xp : ChildSite c false (afterProbe s) := ⟨by simpa only [bit, if_true] using paPC,
      pa.stack.trans a.stack, pa.live, pa.wrapper⟩
    have yp : ChildSite d false (afterProbe t) := ⟨by simpa only [bit, if_true] using pb.pc,
      pb.stack.trans b.stack, pb.live, pb.wrapper⟩
    have jumpPC := (xp.result pa.multiplier).pc.trans (yp.result pb.multiplier).pc.symm
    have jump : publicEvents [powerProductJoin] (mulOutput false (afterProbe s)) =
        publicEvents [powerProductJoin] (mulOutput false (afterProbe t)) := by
      change [( (mulOutput false (afterProbe s)).rip, powerProductJoin, [])] =
        [( (mulOutput false (afterProbe t)).rip, powerProductJoin, [])]
      rw [jumpPC]
    rw [child_events_eq xp yp rsp, jump]

end Crypto.Ed25519.FePow.X86_64
