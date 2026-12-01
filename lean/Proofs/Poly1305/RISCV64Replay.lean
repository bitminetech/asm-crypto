import Proofs.Poly1305.RISCV64Init
import Proofs.ChaCha20.RISCV64BlockScheduling

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.ARM64.Imported (address_delta address_reconstruct read8_of_cell)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodedBytes instructionAt)

def loaded (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Prop :=
  CodeLoaded (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) base bytes

def decodeAt (bytes : List (Array UInt8)) (off : Nat) : Option Op := instructionAt (decoded bytes) off

def fetch (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Option Op := do
  let instruction ← decodeAt bytes (s.pc - base).toNat
  decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc instruction.width)

theorem fetch_loaded {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (code : loaded bytes base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt bytes off = some op) : fetch bytes base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch
  rw [relative]
  change (decodeAt bytes off).bind (fun expect =>
    decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc expect.width)) = _
  rw [parsed, Option.bind_some, pc]
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  unfold decoded at scanned
  obtain ⟨range⟩ := decodedBytes scanned present
  exact range.fetch_code code

def Op.accesses (op : Op) (s : CPU) : List Access :=
  match op with
  | .core instruction => instruction.accesses s
  | .mul .. | .sltu .. => [.fetch s.pc op.width]

theorem Op.accesses_agree {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  cases op with
  | core i => exact i.accesses_agree same
  | mul | sltu => simp [Op.accesses, same.pc]

theorem Op.step_agrees {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t)
    (inside : ∀ a ∈ op.accesses s, a.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  have register (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by simp [Crypto.RISCV64.CPU.reg, same.registers]
  cases op with
  | core i => exact i.step_agrees same inside
  | mul | sltu =>
    exact ⟨by simp [Op.step, same.pc],
      by simp [Op.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, same.registers, register], same.memory⟩

theorem Op.permissions (op : Op) (s : CPU) (p : Addr) : (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | core i => exact i.perm s p
  | mul | sltu => rfl

theorem Op.memory_grants (op : Op) (s : CPU) (p : Addr) (n : Nat) :
    (op.step s).mem.canWrite p n = s.mem.canWrite p n ∧
      (s.mem.canRead p n = true → (op.step s).mem.canRead p n = true) := by
  cases op with
  | core i => exact i.permissions s p n
  | mul | sltu => exact ⟨rfl, id⟩

theorem Op.protected_cell (op : Op) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core i => exact i.protected s p allowed unwritable
  | mul | sltu => rfl

def Op.target : Op → Option Crypto.RISCV64.Reg
  | .core i => i.destination
  | .mul _ d .. | .sltu d .. => some d

theorem Op.keeps_register (op : Op) (s : CPU) (r : Crypto.RISCV64.Reg)
    (outside : op.target ≠ some r) : (op.step s).reg r = s.reg r := by
  cases op with
  | core i => exact i.keeps_register s r outside
  | mul _ dst _ _ | sltu dst _ _ =>
    have other : r ≠ dst := fun h => outside (by rw [h]; rfl)
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [Op.step, zero, other]

def Op.linear : Op → Bool
  | .core i => i.linear
  | .mul .. | .sltu .. => true

theorem Op.linear_pc (op : Op) (linear : op.linear = true) (s : CPU) :
    (op.step s).pc = s.pc + BitVec.ofNat 64 op.width := by
  cases op with
  | core i =>
    cases i with
    | addImmediateWord => rfl
    | core inner =>
      cases inner with
      | sub | lui => rfl
      | jal => simp [Op.linear, Crypto.ChaCha20.RISCV64.Op.linear] at linear
      | scalar i => exact i.linear_pc linear s
  | mul | sltu => rfl

inductive Replay (bytes : List (Array UInt8)) (base : Addr) :
    CPU → List Op → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Replay bytes base s [] [] s
  | step {s out : CPU} {op : Op} {code : List Op} {events : List (List Access)}
      (fetched : fetch bytes base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (later : Replay bytes base (op.step s) code events out) :
      Replay bytes base s (op :: code) (op.accesses s :: events) out

theorem Replay.event_count {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {code : List Op}
    {events : List (List Access)} (replay : Replay bytes base s code events t) : events.length = code.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (· + 1) ih

theorem Replay.keeps_register {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {code : List Op}
    {events : List (List Access)} (run : Replay bytes base s code events t) (r : Crypto.RISCV64.Reg)
    (kept : ∀ op ∈ code, op.target ≠ some r) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step s t op tail events _ _ _ ih =>
    exact (ih (fun i hit => kept i (List.mem_cons_of_mem _ hit))).trans
      (op.keeps_register s r (kept op List.mem_cons_self))

theorem Replay.borrowed_accesses {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {code : List Op} {events : List (List Access)} (replay : Replay bytes base s code events t)
    {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction replay with
  | nil => simp
  | @step s t op tail events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow grant a (List.all_eq_true.mp allowed a belongs)
    · exact ih (grant.preserved (op.permissions s)) step later a belongs

private theorem decoded_range {bytes : List (Array UInt8)} {off : Nat} {op : Op}
    (atSite : decodeAt bytes off = some op) : off + op.width ≤ byteLength bytes := by
  unfold decodeAt instructionAt at atSite
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp atSite
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  unfold decoded at scanned
  obtain ⟨range⟩ := decodedBytes scanned present
  have length := congrArg byteLength range.partition
  have starting : off = byteLength range.before := by simpa using range.address
  rw [starting, ← range.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem fetch_agrees {P : Addr → Prop} {s t : CPU} (bytes : List (Array UInt8)) (base : Addr)
    (agree : BorrowAgreement P s t) (image : ∀ i < byteLength bytes, P (base + BitVec.ofNat 64 i)) :
    fetch bytes base s = fetch bytes base t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - base).toNat
  change (decodeAt bytes off).bind _ = (decodeAt bytes off).bind _
  cases atSite : decodeAt bytes off with
  | none => rfl
  | some op =>
    have room := decoded_range atSite
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j hj
    have inside := List.mem_range.mp hj
    have pc : base + BitVec.ofNat 64 off = s.pc := address_reconstruct base s.pc
    have held : P (s.pc + BitVec.ofNat 64 j) := by rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ held))

inductive ScheduledExecution (bytes : List (Array UInt8)) (base : Addr) {P : Addr → Prop}
    (schedule : MemorySchedule P) : Nat → CPU → List Op → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledExecution bytes base schedule tick s [] [] s
  | step {tick : Nat} {s out : CPU} {op : Op} {code : List Op} {events : List (List Access)}
      (fetched : fetch bytes base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (later : ScheduledExecution bytes base schedule (tick + 1)
        (op.step (s.write (schedule.advance tick s))) code events out) :
      ScheduledExecution bytes base schedule tick s (op :: code)
        (op.accesses (s.write (schedule.advance tick s)) :: events) out

theorem Replay.scheduled {bytes : List (Array UInt8)} {base : Addr} {s t out : CPU} {code : List Op}
    {events : List (List Access)} (replay : Replay bytes base s code events out)
    {P : Addr → Prop} (schedule : MemorySchedule P) (tick : Nat)
    (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (image : ∀ i < byteLength bytes, P (base + BitVec.ofNat 64 i)) :
    ∃ result, ScheduledExecution bytes base schedule tick t code events result ∧ BorrowAgreement P out result := by
  induction replay generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s out op code events fetched grants replay ih =>
    let advanced := t.write (schedule.advance tick t)
    have protectedBefore : BorrowAgreement P s advanced :=
      agreement.trans ⟨rfl, rfl, schedule.preserves tick t⟩
    have observed := op.accesses_agree protectedBefore
    have protectedAccess (a : Access) (read : a ∈ op.accesses s) : a.Within P :=
      within _ List.mem_cons_self a read
    have allowed : (op.accesses advanced).all (Access.permitted advanced.mem) = true := by
      rw [← observed]
      apply List.all_eq_true.mpr
      intro a hit
      rw [← a.permitted_agrees s.mem advanced.mem P protectedBefore.memory (protectedAccess a hit)]
      exact List.all_eq_true.mp grants a hit
    have fetched' := (fetch_agrees bytes base protectedBefore image).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees protectedBefore protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step fetched' allowed remaining, final⟩

theorem align_link (link : Word) (even : link.toNat % 2 = 0) : (link &&& ~~~(1#64)) = link := by
  have low : link.getLsbD 0 = false := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp [even]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases first : i = 0
  · subst i
    rw [BitVec.getLsbD_and, low]
    rfl
  · have mask : (~~~(1#64)).getLsbD i = true := by
      interval_cases i <;> first | decide | contradiction
    rw [BitVec.getLsbD_and, mask, Bool.and_true]

end Crypto.Poly1305.RISCV64
