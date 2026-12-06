import Proofs.Ed25519PublicKey.X86CallerPointFieldBranch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation PointOperation DataArg)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X25519.Mul.X86_64 (SpanOutside stackBase)
open Crypto.X86_64.FieldReplay (loaded)

def coreLocalBytes : PointOperation → Nat
  | .addition => 584
  | .doubling => 392

def coreResultDelta : PointOperation → Val
  | .addition => 768#64
  | .doubling => 448#64

structure PointFieldLinked (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded (pointImage op) base s
  code : CodeAuthority (pointImage op) base auth
  fields : ∀ f : FieldOperation, fieldLoaded f (base + BitVec.ofNat 64 (fieldTarget op f)) s
  fieldCode : ∀ f : FieldOperation, CodeAuthority (fieldImage f) (base + BitVec.ofNat 64 (fieldTarget op f)) auth

structure PointFieldWindows (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  linked : PointFieldLinked op base auth s
  stackRead : FieldReadBytes auth (s.regs.get .rsp) (coreLocalBytes op)
  stackWrite : FieldWriteBytes auth (s.regs.get .rsp) (coreLocalBytes op)
  scratchRead : FieldReadBytes auth (s.regs.get .rsp - 80#64) 80
  scratchWrite : FieldWriteBytes auth (s.regs.get .rsp - 80#64) 80
  outputRead : FieldReadBytes auth (s.regs.get .rbx) 128
  outputWrite : FieldWriteBytes auth (s.regs.get .rbx) 128
  output : s.regs.get .rbx = s.regs.get .rsp + coreResultDelta op
  coefficient : op = .addition → FieldReadBytes auth (base + 3840#64) 32
  coefficientOutside : op = .addition → SpanOutside (base + 3840#64) (s.regs.get .rsp - 80#64)
  coefficientOutsideLink : op = .addition → ∀ j : Fin 32,
    8 ≤ (base + 3840#64 + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat

def slotFits (op : PointOperation) (slot : DataArg) : Prop :=
  match slot with
  | .stack j => j + 32 ≤ coreLocalBytes op
  | .result j => j + 32 ≤ 128

private instance (op : PointOperation) (slot : DataArg) : Decidable (slotFits op slot) := by
  cases slot <;> unfold slotFits <;> infer_instance

def rightFits (op : PointOperation) (i : Fin (pointCallList op).length) : Prop :=
  match (callAt op i).right with
  | .data arg => slotFits op arg
  | .twiceCoefficient => op = .addition

private instance (op : PointOperation) (i : Fin (pointCallList op).length) : Decidable (rightFits op i) := by
  unfold rightFits
  split
  · infer_instance
  · cases op
    · exact isTrue rfl
    · exact isFalse (fun h => nomatch h)

theorem pointCallSlots (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length,
      slotFits op (callAt op i).destination ∧ slotFits op (callAt op i).left ∧ rightFits op i := by
  cases op <;> decide +kernel

private theorem slotRead {op base auth s} (m : PointFieldWindows op base auth s) (a : DataArg) (fit : slotFits op a) :
    FieldReadBytes auth (fieldArgument a s) 32 := by
  intro j bound
  cases a with
  | stack off =>
    change off + 32 ≤ coreLocalBytes op at fit
    change canonical (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact m.stackRead (off + j) (by omega)
  | result off =>
    change off + 32 ≤ 128 at fit
    change canonical (s.regs.get .rbx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rbx + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact m.outputRead (off + j) (by omega)

private theorem slotWrite {op base auth s} (m : PointFieldWindows op base auth s) (a : DataArg) (fit : slotFits op a) :
    FieldWriteBytes auth (fieldArgument a s) 32 := by
  intro j bound
  cases a with
  | stack off =>
    change off + 32 ≤ coreLocalBytes op at fit
    change canonical (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact m.stackWrite (off + j) (by omega)
  | result off =>
    change off + 32 ≤ 128 at fit
    change canonical (s.regs.get .rbx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .rbx + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact m.outputWrite (off + j) (by omega)

private theorem windowAddress {op base auth s} (m : PointFieldWindows op base auth s) (a : DataArg) (fit : slotFits op a) :
    ∃ off < 900, fieldArgument a s = s.regs.get .rsp + BitVec.ofNat 64 off := by
  cases a with
  | stack off =>
    change off + 32 ≤ coreLocalBytes op at fit
    have total : coreLocalBytes op ≤ 584 := by cases op <;> decide
    exact ⟨off, by omega, rfl⟩
  | result off =>
    change off + 32 ≤ 128 at fit
    cases op
    · refine ⟨768 + off, by omega, ?_⟩
      change s.regs.get .rbx + BitVec.ofNat 64 off = _
      rw [m.output, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · refine ⟨448 + off, by omega, ?_⟩
      change s.regs.get .rbx + BitVec.ofNat 64 off = _
      rw [m.output, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

private theorem addrDelta (p a b : Val) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := by ac_rfl
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = (a - b) + (p + b) := by ac_rfl

private theorem operandAboveLink (src : Val) (off : Nat) (fit : off < 900) (j : Fin 32) :
    8 ≤ (src + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val - (src - 8#64)).toNat := by
  have bound := j.isLt
  rw [BitVec.sub_eq_add_neg src 8#64, BitVec.add_assoc, addrDelta, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [BitVec.add_comm _ 8#64, ← BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem leafBelow (src : Val) (off : Nat) (fit : off < 900) :
    SpanOutside (src + BitVec.ofNat 64 off) (src - 80#64) := by
  intro i j
  have ni : i.val < 4 := i.isLt
  have nj : j.val < 8 := j.isLt
  rw [BitVec.sub_eq_add_neg src 80#64, BitVec.add_assoc, addrDelta, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [BitVec.add_comm _ 80#64, ← BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem linkOutside (src : Val) (off : Nat) (fit : off < 900) (j : Fin 8) :
    32 ≤ (src - 8#64 + BitVec.ofNat 64 j.val - (src + BitVec.ofNat 64 off)).toNat := by
  have byte := j.isLt
  have q : BitVec.ofNat 64 (8 - j.val) = 8#64 - BitVec.ofNat 64 j.val :=
    (BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)).symm
  rw [BitVec.sub_eq_add_neg src 8#64, BitVec.add_assoc, addrDelta]
  have order : -8#64 + BitVec.ofNat 64 j.val - BitVec.ofNat 64 off = 0#64 - BitVec.ofNat 64 (8 - j.val + off) := by
    rw [BitVec.ofNat_add, q, ← BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
  rw [order, BitVec.toNat_sub, BitVec.toNat_zero, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem nativeLoaded (f : FieldOperation) (base : Val) (s : Cpu) :
    fieldLoaded f base s = loaded (fieldImage f) base s := by cases f <;> rfl

theorem literalMatches (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length,
      (match (callAt op i).right with
      | .data _ => true
      | .twiceCoefficient =>
        decide (BitVec.ofNat 64 (pointCallArgsOffset op i) + BitVec.ofNat 64 (prepareAddress (callAt op i).destination .rdi).len +
          BitVec.ofNat 64 (prepareAddress (callAt op i).left .rsi).len + 7#64 + 0xcce#64 = 3840#64)) = true := by
  cases op <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pointField_fromWindows {op base auth s} (i : Fin (pointCallList op).length)
    (m : PointFieldWindows op base auth s)
    (pc : s.rip = base + BitVec.ofNat 64 (pointCallArgsOffset op i)) (live : s.ms = none) :
    PointCallAccess op i base auth s ∧ PointFieldBranch op i base auth s ∧
      PointOperandAccess (callAt op i) s (fieldCalled op i s) := by
  let c := callAt op i
  let target := base + BitVec.ofNat 64 (fieldTarget op c.operation)
  let u := fieldCalled op i s
  have jumpWrite : FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8 := by
    intro j fit
    have pos : s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
        s.regs.get .rsp - 80#64 + BitVec.ofNat 64 (72 + j) := by
      rw [BitVec.ofNat_add]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-80#64)]
      rfl
    rw [pos]
    exact m.scratchWrite _ (by omega)
  have canonicalTarget : canonical target = true := by
    have ext : 0 < Crypto.Keccak256.byteLength (fieldImage c.operation) := by
      cases c.operation <;> decide +kernel
    simpa only [BitVec.add_zero] using (m.linked.fieldCode c.operation |>.code 0 ext).1
  have branch := pointFieldBranch_fromMemory i m.linked.text pc m.linked.code live jumpWrite canonicalTarget
  have loadedU : fieldLoaded c.operation target u := by
    have writeRegion (j : Nat) (fit : j < Crypto.Keccak256.byteLength (fieldImage c.operation)) :
        ¬ auth.writable (target + BitVec.ofNat 64 j) :=
      (m.linked.fieldCode c.operation).separate _ ((m.linked.fieldCode c.operation).code j fit).2
    rw [nativeLoaded]
    have known := m.linked.fields c.operation
    rw [nativeLoaded] at known
    intro j fit
    let p := target + BitVec.ofNat 64 j
    have forbid : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat := by
      by_contra! inside
      let n := (p - (s.regs.get .rsp - 8#64)).toNat
      have eq : (s.regs.get .rsp - 8#64) + BitVec.ofNat 64 n = p := Crypto.ARM64.Imported.address_reconstruct _ _
      have granted : auth.writable p := by rw [← eq]; exact (jumpWrite n inside).2
      exact writeRegion j fit granted
    change UInt8.ofBitVec (u.mem.read p) = _
    rw [show u.mem = _ from branch.operands.memory, Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ forbid]
    exact known j fit
  have raw := pointCallSlots op i
  have lhsOk : slotFits op c.left := raw.2.1
  have dstOk : slotFits op c.destination := raw.1
  obtain ⟨leftOff, leftRoom, leftPos⟩ := windowAddress m c.left lhsOk
  obtain ⟨dstOff, dstRoom, dstPos⟩ := windowAddress m c.destination dstOk
  have ret : FieldReturn u := by
    refine ⟨?_, ?_⟩
    · rw [show u.mem.readSize .q (u.regs.get .rsp) = _ from branch.returnWord]; exact branch.returnCanonical
    · intro j
      rw [show u.regs.get .rsp = _ from branch.operands.stack, show u.regs.get .rdi = _ from branch.operands.dst, dstPos]
      exact linkOutside _ dstOff dstRoom j
  have rhs : FieldReadBytes auth (u.regs.get .rdx) 32 ∧ SpanOutside (u.regs.get .rdx) (s.regs.get .rsp - 80#64) ∧
      (∀ j : Fin 32, 8 ≤ (u.regs.get .rdx + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat) := by
    rw [show u.regs.get .rdx = _ from branch.operands.right]
    cases right : c.right with
    | data arg =>
      have allowed : slotFits op arg := by
        have choice := raw.2.2
        unfold rightFits at choice
        change (match c.right with | .data arg => slotFits op arg | .twiceCoefficient => op = .addition) at choice
        rw [right] at choice
        exact choice
      obtain ⟨off, fit, eq⟩ := windowAddress m arg allowed
      rw [rightArgument, right]
      refine ⟨slotRead m arg allowed, ?_, ?_⟩
      · change SpanOutside (fieldArgument arg s) (s.regs.get .rsp - 80#64)
        rw [eq]
        exact leafBelow _ off fit
      · intro j
        change 8 ≤ (fieldArgument arg s + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 8#64)).toNat
        rw [eq]
        exact operandAboveLink _ off fit j
    | twiceCoefficient =>
      have addOnly : op = .addition := by
        have choice := raw.2.2
        unfold rightFits at choice
        change (match c.right with | .data arg => slotFits op arg | .twiceCoefficient => op = .addition) at choice
        rw [right] at choice
        exact choice
      have lit := literalMatches op i
      change (match c.right with | .data _ => true | .twiceCoefficient => _) = true at lit
      rw [right] at lit
      have eq : rightArgument c s = base + 3840#64 := by
        rw [rightArgument, right, pc]
        have x := of_decide_eq_true lit
        simp only [BitVec.add_assoc] at x ⊢
        rw [x]
      rw [eq]
      exact ⟨m.coefficient addOnly, m.coefficientOutside addOnly, m.coefficientOutsideLink addOnly⟩
  have spill : stackBase u = s.regs.get .rsp - 80#64 := by
    rw [stackBase, show u.regs.get .rsp = _ from branch.operands.stack, BitVec.sub_sub]
    rfl
  have state : FieldCallMemory c.operation target auth u := by
    refine ⟨loadedU, m.linked.fieldCode c.operation, branch.pc, branch.live, ?_, rhs.1, ?_, ?_, ret.target,
      ret.outside, ?_, ?_, ?_, ?_⟩
    · rw [show u.regs.get .rsi = _ from branch.operands.left]; exact slotRead m c.left lhsOk
    · rw [show u.regs.get .rdi = _ from branch.operands.dst]; exact slotWrite m c.destination dstOk
    · intro j fit
      rw [show u.regs.get .rsp = _ from branch.operands.stack]
      have p : s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
          s.regs.get .rsp - 80#64 + BitVec.ofNat 64 (72 + j) := by
        rw [BitVec.ofNat_add]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rw [← BitVec.add_assoc (-80#64)]
        rfl
      rw [p]
      exact m.scratchRead _ (by omega)
    · intro _; rw [spill]; exact fun j h => m.scratchRead j (by omega)
    · intro _; rw [spill]; exact fun j h => m.scratchWrite j (by omega)
    · intro _; rw [spill, show u.regs.get .rsi = _ from branch.operands.left, leftPos]; exact leafBelow _ leftOff leftRoom
    · intro _; rw [spill]; exact rhs.2.1
  have useful : PointOperandAccess c s u := by
    refine ⟨live, ret, ?_, ?_⟩
    · intro j
      rw [leftPos]
      exact operandAboveLink _ leftOff leftRoom j
    · intro j
      rw [← branch.operands.right]
      exact rhs.2.2 j
  exact ⟨⟨branch.args, branch.branch, fieldCall_fromMemory state⟩, branch, useful⟩

end Crypto.Ed25519.PublicKey.X86_64
