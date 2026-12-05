import Proofs.BlsFp12CyclotomicPow.RISCVFragments
import Proofs.Poly1305.RISCV64Replay

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)

def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

def fetch (base : Addr) (s : CPU) : Option Op := do
  let op ← decodeAt (s.pc - base).toNat
  decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)

structure LinkedCodeLoaded (base : Addr) (m : Crypto.RISCV64.Memory) : Prop where
  bytes : CodeLoaded (readCode m) (base) riscvInstructions
  readOnly : ∀ (i : Nat), i < byteLength riscvInstructions →
    let p := m.perm (base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

theorem decoded_bytes {off : Nat} {op : Op}
    (decoded : decodeAt off = some op) : Nonempty (DecodedBytes decodeChunk Op.width riscvInstructions 0 off op) := by
  unfold decodeAt instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem decode_extent {off : Nat} {op : Op} (decoded : decodeAt off = some op) :
    off + op.width ≤ byteLength riscvInstructions := by
  obtain ⟨site⟩ := decoded_bytes decoded
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem fetch_loaded {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (loaded : LinkedCodeLoaded base s.mem) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : decodeAt off = some op) : fetch base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (decodeAt (s.pc - base).toNat).bind
    (fun op => decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)) = _
  rw [relative, decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := decoded_bytes decoded
  exact site.fetch_code (loaded.bytes)

theorem fetch_agrees {P : Addr → Prop} {s t : CPU} (base : Addr)
    (agree : BorrowAgreement P s t) (code : ∀ i < byteLength riscvInstructions, P (base + BitVec.ofNat 64 i)) :
    fetch base s = fetch base t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - base).toNat
  change (decodeAt off).bind _ = (decodeAt off).bind _
  cases atSite : decodeAt off with
  | none => rfl
  | some op =>
    have room := decode_extent atSite
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have inside := List.mem_range.mp member
    have pc : base + BitVec.ofNat 64 off = s.pc := address_reconstruct _ _
    have protectedByte : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ protectedByte))

theorem fetch_access (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | branchNegative | branchNonnegative | shiftRight => simp [Op.accesses, Op.width]
  | core poly =>
    change Access.fetch s.pc poly.width ∈ poly.accesses s
    cases poly with
    | mul | sltu => simp [Crypto.Poly1305.RISCV64.Op.accesses]
    | core work =>
      cases work with
      | addImmediateWord => simp [Crypto.Poly1305.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.width]
      | core inner =>
        cases inner <;> simp [Crypto.Poly1305.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.width,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.width]

theorem Op.accesses_agree {P : Addr → Prop} {s t : CPU} (op : Op) (agree : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  cases op with
  | core inner => exact inner.accesses_agree agree
  | branchNegative | branchNonnegative | shiftRight => simp only [Op.accesses, agree.pc]

theorem Op.step_agrees {P : Addr → Prop} {s t : CPU} (op : Op) (agree : BorrowAgreement P s t)
    (inside : ∀ a ∈ op.accesses s, a.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  have regs (reg : Crypto.RISCV64.Reg) : s.reg reg = t.reg reg := by unfold CPU.reg; rw [agree.registers]
  cases op with
  | core inner => exact inner.step_agrees agree inside
  | shiftRight d r count =>
    exact ⟨by simp only [Op.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [Op.step, CPU.put, CPU.advance, agree.registers, regs], agree.memory⟩
  | branchNegative reg offset =>
    by_cases taken : (t.reg reg).toInt < 0 <;>
      simp only [Op.step, regs, taken, if_true, if_false]
    · exact ⟨congrArg (· + offset) agree.pc, agree.registers, agree.memory⟩
    · exact ⟨congrArg (· + 4#64) agree.pc, agree.registers, agree.memory⟩
  | branchNonnegative reg offset =>
    by_cases taken : 0 ≤ (t.reg reg).toInt <;>
      simp only [Op.step, regs, taken, if_true, if_false]
    · exact ⟨congrArg (· + offset) agree.pc, agree.registers, agree.memory⟩
    · exact ⟨congrArg (· + 4#64) agree.pc, agree.registers, agree.memory⟩

theorem Op.permissions (op : Op) (s : CPU) (p : Addr) : (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | core inner => exact inner.permissions s p
  | branchNegative | branchNonnegative => simp only [Op.step]; split <;> rfl
  | shiftRight => rfl

theorem Op.protected_cell (op : Op) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core inner => exact inner.protected_cell s p allowed unwritable
  | branchNegative | branchNonnegative => simp only [Op.step]; split <;> rfl
  | shiftRight => rfl

inductive LinkedReplay (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : LinkedReplay base s [] s
  | step {s t : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetch base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : LinkedReplay base (op.step s) events t) :
      LinkedReplay base s (op.accesses s :: events) t

theorem LinkedReplay.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (front : LinkedReplay base s a t) (back : LinkedReplay base t b u) : LinkedReplay base s (a ++ b) u := by
  induction front with
  | nil => exact back
  | step fetched grants _ ih => exact .step fetched grants (ih back)

theorem LinkedCodeLoaded.after_step {base : Addr} {s : CPU} {op : Op}
    (code : LinkedCodeLoaded base s.mem) (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    LinkedCodeLoaded base (op.step s).mem := by
  constructor
  · intro i inside
    have same := op.protected_cell s (base + BitVec.ofNat 64 i) allowed (code.readOnly i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (code.bytes i inside)
  · intro i inside
    simpa only [op.permissions] using code.readOnly i inside

theorem LinkedReplay.keeps_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events t) (code : LinkedCodeLoaded base s.mem) : LinkedCodeLoaded base t.mem := by
  induction run with
  | nil => exact code
  | step _ allowed _ ih => exact ih (code.after_step allowed)

theorem LinkedReplay.borrowed_accesses {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events t) {scope : BorrowScope} (authority : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s t op events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a belongs)
    · exact ih (authority.preserved (op.permissions s)) step later a belongs

inductive LinkedSchedule (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : LinkedSchedule base schedule tick s [] s
  | step {tick : Nat} {s t : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetch base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (tail : LinkedSchedule base schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events t) :
      LinkedSchedule base schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) t

theorem LinkedReplay.scheduled {base : Addr} {s t u : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events u) {P : Addr → Prop} (schedule : MemorySchedule P)
    (tick : Nat) (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (code : ∀ (i : Nat), i < byteLength riscvInstructions → P (base + BitVec.ofNat 64 i)) :
    ∃ result, LinkedSchedule base schedule tick t events result ∧ BorrowAgreement P u result := by
  induction run generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s u op events fetched grants _ ih =>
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
    have memoryFetch := (fetch_agrees base before code).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees before protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step memoryFetch allowed remaining, final⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
