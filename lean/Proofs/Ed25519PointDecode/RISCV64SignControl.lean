import Proofs.Ed25519PointDecode.RISCV64RootFinish

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width Branch)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute dataEvents Op scalar)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode observePolyCode_length)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

def chooseSign (bit : Nat) (x : Encoding) : Option Bool :=
  if ofLE x = 0 ∧ bit = 1 then none
  else if ofLE x % 2 = bit then some false
  else some true

theorem chooseSign_reference (bit : Nat) (x : Encoding) :
    (chooseSign bit x).map (fun negate => if negate then freeze (sub PointDecode.zero x) else x) =
      signCalls bit x := by
  unfold chooseSign signCalls
  by_cases zero : ofLE x = 0 ∧ bit = 1
  · rw [if_pos zero, if_pos zero]
    rfl
  · rw [if_neg zero, if_neg zero]
    by_cases parity : ofLE x % 2 = bit
    · rw [if_pos parity, if_pos parity]
      rfl
    · rw [if_neg parity, if_neg parity]
      rfl

def signPC (choice : Option Bool) : Addr :=
  match choice with
  | none => 556#64
  | some false => 474#64
  | some true => 456#64

theorem signChecks_keep (s : CPU) :
    (execute checkNonzero s).reg 8#5 = s.reg 8#5 ∧
    (execute checkParity s).reg 8#5 = s.reg 8#5 ∧
    (execute checkParity s).reg 9#5 = s.reg 9#5 := by
  simp (config := { decide := true }) [checkNonzero, nonzeroWords, checkParity, loadLimb, execute,
    scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, Branch.taken, CPU.advance, CPU.put, CPU.reg]
  repeat split <;> simp_all

def signInitialParts (x : Encoding) : List Part :=
  [.control .nonzero] ++ if ofLE x = 0 then [.control .negativeZero] else []

def signControlParts (bit : Nat) (x : Encoding) : List Part :=
  signInitialParts x ++ if ofLE x = 0 ∧ bit = 1 then [] else [.control .parity]

structure SignControl (base : Addr) (scope : BorrowScope) (s out : CPU)
    (choice : Option Bool) (events : List (List Access)) (original : CPU) (parts : List Part) : Prop where
  sail : BorrowedSailTrace scope.protected s events out
  observed : PublicTrace base original parts events
  count : events.length ≤ 64
  pc : out.pc = base + signPC choice
  mem : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 8#5 = s.reg 8#5
  sign : out.reg 9#5 = s.reg 9#5

set_option maxRecDepth 16000 in
theorem signControlSail {base : Addr} {root : BorrowScope} {s original : CPU} {x : Encoding} {bit : Nat}
    (ctx : PrefixContext base root s) (pc : s.pc = base + 420#64)
    (payload : fieldAt s (localField s 96).base = x)
    (sign : (s.reg 9#5).toNat = bit) (binary : bit ≤ 1)
    (nonzeroData : ∀ a ∈ dataEvents checkNonzero s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (parityData : ∀ state, state.mem = s.mem → state.reg 2#5 = s.reg 2#5 →
      ∀ a ∈ dataEvents checkParity state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (frame : s.reg 2#5 = localStack original) :
    ∃ out events, SignControl base root s out (chooseSign bit x) events original (signControlParts bit x) := by
  have even : base.toNat % 2 = 0 := by have h := ctx.placement.baseAligned; omega
  let nonzero := execute checkNonzero s
  have nonzeroPath := checkNonzeroSail ctx.wrapper pc (evenSite even (by decide) pc) ctx.rights nonzeroData
  obtain ⟨branch, mem, stack, sgn⟩ := checkNonzero_effect s
  have nzTrace := PublicTrace.single (PublicPart.localControl .nonzero (by decide) (by decide) pc frame)
  have output := (signChecks_keep s).1
  have isZero : zeroWords s ↔ ofLE x = 0 := by
    rw [zeroWords_iff]
    change ofLE (fieldAt s (localField s 96).base) = 0 ↔ _
    rw [payload]
  have parity (entry : CPU) (prefixEvents : List (List Access))
      (path : BorrowedSailTrace root.protected s prefixEvents entry) (prior : prefixEvents.length ≤ 32) (site : entry.pc = base + 446#64)
      (memory : entry.mem = s.mem) (st : entry.reg 2#5 = s.reg 2#5)
      (o : entry.reg 8#5 = s.reg 8#5) (sg : entry.reg 9#5 = s.reg 9#5)
      (yes : ¬(ofLE x = 0 ∧ bit = 1))
      (observed : PublicTrace base original (signInitialParts x) prefixEvents) :
      ∃ out events, SignControl base root s out (chooseSign bit x) events original (signControlParts bit x) := by
    let out := execute checkParity entry
    have taken := checkParitySail (ctx.wrapper.native path) site (evenSite even (by decide) site)
      (ctx.rights.preserved path.permissions) (parityData entry memory st)
    obtain ⟨dest, stable, sp⟩ := checkParity_effect entry
    have head : (localWord entry 96).toNat % 2 = ofLE x % 2 := by
      rw [← slotWords_parity]
      change ofLE (fieldAt entry (localField entry 96).base) % 2 = _
      rw [show (localField entry 96).base = (localField s 96).base by simp only [localField, st],
        fieldAt_memory memory, payload]
    have ⟨_, keepO, keepS⟩ := signChecks_keep entry
    have parityTrace := PublicTrace.single
      (PublicPart.localControl .parity (by decide) (by decide) site (st.trans frame))
    refine ⟨out, _, path.append taken, ?_, ?_, ?_, stable.trans memory, sp.trans st, keepO.trans o, keepS.trans sg⟩
    · simpa only [signControlParts, if_neg yes] using observed.append parityTrace
    · simp only [List.length_append, observePolyCode_length]
      have fit : checkParity.length ≤ 32 := by decide +kernel
      omega
    change out.pc = _ at dest
    rw [dest, site, head, sg, sign, chooseSign, if_neg yes]
    by_cases eq : ofLE x % 2 = bit
    · rw [if_pos eq, if_pos eq, BitVec.add_assoc]
      rfl
    · rw [if_neg eq, if_neg eq, BitVec.add_assoc]
      rfl
  by_cases xZero : ofLE x = 0
  · have zeroEdge : nonzero.pc = base + 444#64 := by
      change nonzero.pc = _ at branch
      rw [branch, if_pos (isZero.mpr xZero), pc, BitVec.add_assoc]
      rfl
    let checked := execute checkNegativeZero nonzero
    have negPath := checkNegativeZeroSail (ctx.wrapper.native nonzeroPath) zeroEdge
      (evenSite even (by decide) zeroEdge) (ctx.rights.preserved nonzeroPath.permissions)
    obtain ⟨edge, unchanged, regs⟩ := checkNegativeZero_effect nonzero
    have keep (r : BitVec 5) : checked.reg r = nonzero.reg r := by
      change (execute checkNegativeZero nonzero).reg r = _
      simp only [CPU.reg, regs]
    have negTrace := PublicTrace.single
      (PublicPart.localControl .negativeZero (by decide) (by decide) zeroEdge (stack.trans frame))
    have zeroTrace : PublicTrace base original (signInitialParts x) (observePolyCode checkNonzero s ++ observePolyCode checkNegativeZero nonzero) := by
      simpa only [signInitialParts, if_pos xZero] using nzTrace.append negTrace
    by_cases b : bit = 1
    · have nonzeroSign : nonzero.reg 9#5 ≠ 0#64 := by
        intro h
        rw [show nonzero.reg 9#5 = s.reg 9#5 from sgn] at h
        rw [b, h] at sign
        contradiction
      have target : checked.pc = base + signPC (chooseSign bit x) := by
        change checked.pc = _ at edge
        rw [edge, if_neg nonzeroSign, zeroEdge, BitVec.add_assoc, chooseSign, if_pos ⟨xZero, b⟩]
        rfl
      refine ⟨checked, _, nonzeroPath.append negPath, ?_, by simp only [List.length_append, observePolyCode_length]; decide +kernel, target, unchanged.trans mem,
        (keep _).trans stack, (keep _).trans output, (keep _).trans sgn⟩
      simpa only [signControlParts, if_pos (And.intro xZero b), List.append_nil] using zeroTrace
    · have bit0 : bit = 0 := by omega
      have zeroSign : nonzero.reg 9#5 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [show nonzero.reg 9#5 = s.reg 9#5 from sgn, sign, bit0]
        rfl
      have site : checked.pc = base + 446#64 := by
        change checked.pc = _ at edge
        rw [edge, if_pos zeroSign, zeroEdge, BitVec.add_assoc]
        rfl
      exact parity checked _ (nonzeroPath.append negPath) (by simp only [List.length_append, observePolyCode_length]; decide +kernel) site (unchanged.trans mem)
        ((keep _).trans stack) ((keep _).trans output) ((keep _).trans sgn) (fun h => b h.2) zeroTrace
  · have site : nonzero.pc = base + 446#64 := by
      change nonzero.pc = _ at branch
      rw [branch, if_neg (fun h => xZero (isZero.mp h)), pc, BitVec.add_assoc]
      rfl
    exact parity nonzero _ nonzeroPath (by simp only [observePolyCode_length]; decide +kernel) site mem stack output sgn (fun h => xZero h.1)
      (by simpa only [signInitialParts, if_neg xZero, List.append_nil] using nzTrace)

end Crypto.Ed25519.PointDecode.RISCV64
