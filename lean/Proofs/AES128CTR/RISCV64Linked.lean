import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.HMACSHA256.RISCV64Borrowing

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell readSized_cells_eq)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)

inductive CtrRoutine
  | wrapper | expand | xor | encrypt | bitslice | sbox | mix
  deriving DecidableEq

def CtrRoutine.offset : CtrRoutine → Nat
  | .wrapper => ctrOffset
  | .expand => expandOffset
  | .xor => ctrXorOffset
  | .encrypt => encrypt4Offset
  | .bitslice => bitsliceOffset
  | .sbox => sboxOffset
  | .mix => mixOffset

def CtrRoutine.bytes : CtrRoutine → List (Array UInt8)
  | .wrapper => ctrInstructions
  | .expand => expandInstructions
  | .xor => ctrXorInstructions
  | .encrypt => encrypt4Instructions
  | .bitslice => bitsliceInstructions
  | .sbox => sboxInstructions
  | .mix => mixInstructions

def CtrRoutine.address (r : CtrRoutine) (base : Addr) : Addr := base + BitVec.ofNat 64 r.offset

def CtrRoutine.decode (r : CtrRoutine) (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength r.bytes) 0 r.bytes) off

private def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

def CtrRoutine.fetch (r : CtrRoutine) (base : Addr) (s : CPU) : Option Op := do
  let op ← r.decode (s.pc - r.address base).toNat
  decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)

structure CtrCodeLoaded (base : Addr) (m : Crypto.RISCV64.Memory) : Prop where
  bytes : ∀ r : CtrRoutine, CodeLoaded (readCode m) (r.address base) r.bytes
  readOnly : ∀ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes →
    let p := m.perm (r.address base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

private theorem CtrRoutine.decoded_bytes {r : CtrRoutine} {off : Nat} {op : Op}
    (decoded : r.decode off = some op) : Nonempty (DecodedBytes decodeChunk Op.width r.bytes 0 off op) := by
  unfold decode instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem CtrRoutine.decode_extent {r : CtrRoutine} {off : Nat} {op : Op} (decoded : r.decode off = some op) :
    off + op.width ≤ byteLength r.bytes := by
  obtain ⟨site⟩ := r.decoded_bytes decoded
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem CtrRoutine.fetch_loaded {r : CtrRoutine} {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (loaded : CtrCodeLoaded base s.mem) (pc : s.pc = r.address base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : r.decode off = some op) : r.fetch base s = some op := by
  have relative : (s.pc - r.address base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (r.decode (s.pc - r.address base).toNat).bind
    (fun op => decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)) = _
  rw [relative, decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := r.decoded_bytes decoded
  exact site.fetch_code (loaded.bytes r)

theorem CtrRoutine.fetch_agrees {P : Addr → Prop} {s t : CPU} (r : CtrRoutine) (base : Addr)
    (agree : BorrowAgreement P s t) (code : ∀ i < byteLength r.bytes, P (r.address base + BitVec.ofNat 64 i)) :
    r.fetch base s = r.fetch base t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - r.address base).toNat
  change (r.decode off).bind _ = (r.decode off).bind _
  cases atSite : r.decode off with
  | none => rfl
  | some op =>
    have room := r.decode_extent atSite
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have inside := List.mem_range.mp member
    have pc : r.address base + BitVec.ofNat 64 off = s.pc := address_reconstruct _ _
    have protectedByte : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ protectedByte))

theorem Op.accesses_agree {P : Addr → Prop} {s t : CPU} (op : Op) (agree : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  have regs (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by unfold CPU.reg; rw [agree.registers]
  cases op with
  | core op => exact op.accesses_agree agree
  | loadUnsignedWord => simp only [Op.accesses, agree.pc, regs]
  | setIfZero | xorImmediate | branchNonnegative => simp only [Op.accesses, agree.pc]

theorem Op.step_agrees {P : Addr → Prop} {s t : CPU} (op : Op) (agree : BorrowAgreement P s t)
    (inside : ∀ a ∈ op.accesses s, a.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  have regs (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by unfold CPU.reg; rw [agree.registers]
  cases op with
  | core op => exact op.step_agrees agree inside
  | loadUnsignedWord d r off =>
    let p := s.reg r + off
    have range := inside (.read p .word) (by simp [Op.accesses, p])
    have read : (s.mem.read32 (s.reg r + off)).zeroExtend 64 = (t.mem.read32 (t.reg r + off)).zeroExtend 64 := by
      rw [← regs r]
      exact readSized_cells_eq s.mem t.mem p .W32 false (fun j hi => agree.memory _ (range j hi))
    exact ⟨by simp only [Op.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [Op.step, CPU.put, CPU.advance, agree.registers, read], agree.memory⟩
  | setIfZero d r =>
    exact ⟨by simp only [Op.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [Op.step, CPU.put, CPU.advance, agree.registers, regs], agree.memory⟩
  | xorImmediate d r off =>
    exact ⟨by simp only [Op.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [Op.step, CPU.put, CPU.advance, agree.registers, regs], agree.memory⟩
  | branchNonnegative r off =>
    simp only [Op.step, regs, agree.pc]
    split <;> exact ⟨by simp only [Crypto.RISCV64.pc_advance, agree.pc], agree.registers, agree.memory⟩

theorem Op.permissions (op : Op) (s : CPU) (p : Addr) : (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | core op => exact op.permissions s p
  | loadUnsignedWord | setIfZero | xorImmediate => rfl
  | branchNonnegative => simp only [Op.step]; split <;> rfl

theorem Op.protected_cell (op : Op) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact op.protected_cell s p allowed unwritable
  | loadUnsignedWord | setIfZero | xorImmediate => rfl
  | branchNonnegative => simp only [Op.step]; split <;> rfl

inductive CtrNativeRun (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : CtrNativeRun base s [] s
  | step {s t : CPU} {r : CtrRoutine} {op : Op} {events : List (List Access)}
      (fetched : r.fetch base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : CtrNativeRun base (op.step s) events t) :
      CtrNativeRun base s (op.accesses s :: events) t

theorem CtrNativeRun.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (front : CtrNativeRun base s a t) (back : CtrNativeRun base t b u) : CtrNativeRun base s (a ++ b) u := by
  induction front with
  | nil => exact back
  | step fetched grants _ ih => exact .step fetched grants (ih back)

theorem CtrCodeLoaded.after_step {base : Addr} {s : CPU} {op : Op}
    (code : CtrCodeLoaded base s.mem) (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    CtrCodeLoaded base (op.step s).mem := by
  constructor
  · intro r i inside
    have same := op.protected_cell s (r.address base + BitVec.ofNat 64 i) allowed (code.readOnly r i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (code.bytes r i inside)
  · intro r i inside
    simpa only [op.permissions] using code.readOnly r i inside

theorem CtrNativeRun.keeps_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (code : CtrCodeLoaded base s.mem) : CtrCodeLoaded base t.mem := by
  induction run with
  | nil => exact code
  | step _ allowed _ ih => exact ih (code.after_step allowed)

set_option maxRecDepth 8192 in
private theorem CtrRoutine.keeps_platform_register (r : CtrRoutine) (reg : Crypto.RISCV64.Reg)
    (platform : reg = 3#5 ∨ reg = 4#5) {off : Nat} {op : Op}
    (decoded : r.decode off = some op) : op.registerTarget ≠ some reg := by
  have preserved : r.bytes.all (fun bytes =>
      match decodeChunk bytes with
      | none => true
      | some instruction => decide (instruction.registerTarget ≠ some reg)) = true := by
    rcases platform with rfl | rfl <;> cases r <;> decide +kernel
  obtain ⟨site⟩ := r.decoded_bytes decoded
  have split := congrArg (fun chunks => site.bytes ∈ chunks) site.partition
  have member : site.bytes ∈ r.bytes := split.mpr (by simp)
  have checked := List.all_eq_true.mp preserved site.bytes member
  rw [site.decoded] at checked
  exact of_decide_eq_true checked

theorem CtrNativeRun.keeps_platform_register {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (code : CtrCodeLoaded base s.mem) (reg : Crypto.RISCV64.Reg)
    (platform : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg := by
  induction run with
  | nil => rfl
  | @step s t r op events fetched grants _ ih =>
    let off := (s.pc - r.address base).toNat
    have decoded : r.decode off = some op := by
      cases result : r.decode off with
      | none =>
        change (r.decode off).bind _ = some op at fetched
        simp [result] at fetched
      | some expected =>
        have pc : s.pc = r.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
        have expectedFetch := r.fetch_loaded code pc (BitVec.isLt _) result
        exact expectedFetch.symm.trans fetched
    exact (ih (code.after_step grants)).trans
      (op.keeps_register s reg (r.keeps_platform_register reg platform decoded))

theorem CtrNativeRun.borrowed_accesses {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) {scope : BorrowScope} (authority : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s t r op events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a belongs)
    · exact ih (authority.preserved (op.permissions s)) step later a belongs

inductive CtrScheduledRun (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : CtrScheduledRun base schedule tick s [] s
  | step {tick : Nat} {s t : CPU} {r : CtrRoutine} {op : Op} {events : List (List Access)}
      (fetched : r.fetch base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (tail : CtrScheduledRun base schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events t) :
      CtrScheduledRun base schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) t

theorem CtrNativeRun.scheduled {base : Addr} {s t u : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events u) {P : Addr → Prop} (schedule : MemorySchedule P)
    (tick : Nat) (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (code : ∀ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes → P (r.address base + BitVec.ofNat 64 i)) :
    ∃ result, CtrScheduledRun base schedule tick t events result ∧ BorrowAgreement P u result := by
  induction run generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s u r op events fetched grants _ ih =>
    let advanced := t.write (schedule.advance tick t)
    have before : BorrowAgreement P s advanced := agreement.trans ⟨rfl, rfl, schedule.preserves tick t⟩
    have observed := op.accesses_agree before
    have protectedAccess (a : Access) (hit : a ∈ op.accesses s) : a.Within P := within _ List.mem_cons_self a hit
    have allowed : (op.accesses advanced).all (Access.permitted advanced.mem) = true := by
      rw [← observed]
      apply List.all_eq_true.mpr
      intro a hit
      rw [← a.permitted_agrees s.mem advanced.mem P before.memory (protectedAccess a hit)]
      exact List.all_eq_true.mp grants a hit
    have memoryFetch := (r.fetch_agrees base before (code r)).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees before protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step memoryFetch allowed remaining, final⟩

end Crypto.AES128CTR.RISCV64
