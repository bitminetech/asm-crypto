import Proofs.KzgRootsOfUnity.RISCVCode
import Proofs.KzgFrInverse.RISCVLinked
import Proofs.KzgFrInverse.RISCVMultiplyLift
import Proofs.KzgFrFromU64.RISCVPath

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)



def powerAnchor (base : Addr) : Addr :=
  powerBase base - BitVec.ofInt 64 Crypto.Kzg.FrInverse.riscvPowerDelta

inductive Routine
  | roots
  | generator
  | inverse
  | power
  | multiply
  deriving DecidableEq

def Routine.bytes : Routine → List (Array UInt8)
  | .roots => riscvInstructions
  | .generator => Crypto.Kzg.FrFromU64.riscvInstructions
  | .inverse => Crypto.Kzg.FrInverse.riscvInverseInstructions
  | .power => Crypto.Kzg.FrInverse.riscvPowerInstructions
  | .multiply => Crypto.Kzg.FrMul.riscvInstructions

def Routine.address (r : Routine) (base : Addr) : Addr :=
  match r with
  | .roots => base
  | .generator => fromU64Base base
  | .inverse => powerAnchor base
  | .power => powerBase base
  | .multiply => multiplyBase base

def embedScalar (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core (.core op))

def Routine.decodeChunk (routine : Routine) : Array UInt8 → Option Op :=
  match routine with
  | .roots => Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk
  | .generator => fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).map embedScalar
  | .inverse | .power | .multiply =>
    fun bytes => (Crypto.Kzg.FrInverse.RISCV64.decodeChunk bytes).map .core

theorem Op.permissions (op : Op) (s : CPU) (p : Addr) : (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | core op => exact op.permissions s p
  | shiftLeft => rfl

theorem Op.protected_cell (op : Op) (s : CPU) (p : Addr)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true)
    (readonly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact op.protected_cell s p grants readonly
  | shiftLeft => rfl

theorem Op.accesses_agree (op : Op) {P : Addr → Prop} {s t : CPU} (agree : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  cases op with
  | core op => exact op.accesses_agree agree
  | shiftLeft => simp [Op.accesses, agree.pc]

theorem Op.step_agrees (op : Op) {P : Addr → Prop} {s t : CPU} (agree : BorrowAgreement P s t)
    (within : ∀ access ∈ op.accesses s, access.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | core op => exact op.step_agrees agree within
  | shiftLeft dst src count =>
    have read (r : Crypto.RISCV64.Reg) : s.reg r = t.reg r := by unfold CPU.reg; rw [agree.registers]
    exact ⟨by simp only [Op.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [Op.step, CPU.put, CPU.advance, read, agree.registers], agree.memory⟩

def Routine.decode (r : Routine) (off : Nat) : Option Op :=
  instructionAt (decodeSequence r.decodeChunk Op.width (byteLength r.bytes) 0 r.bytes) off

private def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

def Routine.fetch (r : Routine) (base : Addr) (s : CPU) : Option Op := do
  let op ← r.decode (s.pc - r.address base).toNat
  r.decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)

structure LinkedCodeLoaded (base : Addr) (m : Crypto.RISCV64.Memory) : Prop where
  bytes : ∀ r : Routine, CodeLoaded (readCode m) (r.address base) r.bytes
  readOnly : ∀ (r : Routine) (i : Nat), i < byteLength r.bytes →
    let p := m.perm (r.address base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

theorem Routine.decoded_bytes {r : Routine} {off : Nat} {op : Op}
    (decoded : r.decode off = some op) : Nonempty (DecodedBytes r.decodeChunk Op.width r.bytes 0 off op) := by
  unfold decode instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem Routine.decode_extent {r : Routine} {off : Nat} {op : Op} (decoded : r.decode off = some op) :
    off + op.width ≤ byteLength r.bytes := by
  obtain ⟨site⟩ := r.decoded_bytes decoded
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem Routine.fetch_loaded {r : Routine} {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (loaded : LinkedCodeLoaded base s.mem) (pc : s.pc = r.address base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : r.decode off = some op) : r.fetch base s = some op := by
  have relative : (s.pc - r.address base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (r.decode (s.pc - r.address base).toNat).bind
    (fun op => r.decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)) = _
  rw [relative, decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := r.decoded_bytes decoded
  exact site.fetch_code (loaded.bytes r)

theorem Routine.fetch_agrees {P : Addr → Prop} {s t : CPU} (r : Routine) (base : Addr)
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
    apply congrArg r.decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have inside := List.mem_range.mp member
    have pc : r.address base + BitVec.ofNat 64 off = s.pc := address_reconstruct _ _
    have protectedByte : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ protectedByte))

inductive LinkedReplay (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : LinkedReplay base s [] s
  | step {s t : CPU} {r : Routine} {op : Op} {events : List (List Access)}
      (fetched : r.fetch base s = some op)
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
  · intro r i inside
    have same := op.protected_cell s (r.address base + BitVec.ofNat 64 i) allowed (code.readOnly r i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (code.bytes r i inside)
  · intro r i inside
    simpa only [op.permissions] using code.readOnly r i inside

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
  | @step s t r op events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a belongs)
    · exact ih (authority.preserved (op.permissions s)) step later a belongs

inductive LinkedSchedule (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : LinkedSchedule base schedule tick s [] s
  | step {tick : Nat} {s t : CPU} {r : Routine} {op : Op} {events : List (List Access)}
      (fetched : r.fetch base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (tail : LinkedSchedule base schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events t) :
      LinkedSchedule base schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) t

theorem LinkedReplay.scheduled {base : Addr} {s t u : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events u) {P : Addr → Prop} (schedule : MemorySchedule P)
    (tick : Nat) (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (code : ∀ (r : Routine) (i : Nat), i < byteLength r.bytes → P (r.address base + BitVec.ofNat 64 i)) :
    ∃ result, LinkedSchedule base schedule tick t events result ∧ BorrowAgreement P u result := by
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



theorem Op.readable (op : Op) (s : CPU) (p : Addr) (n : Nat)
    (allowed : s.mem.canRead p n = true) : (op.step s).mem.canRead p n = true := by
  cases op with
  | shiftLeft => exact allowed
  | core op =>
    cases op with
    | shiftRight => exact allowed
    | core inner =>
      cases inner with
      | core scalar => exact (scalar.memory_grants s p n).2 allowed
      | loadUnsignedWord | setIfZero | xorImmediate => exact allowed
      | branchNonnegative =>
        simp only [Op.step, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step]
        split <;> exact allowed

theorem LinkedReplay.keeps_permission {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t routine op events fetched grants tail ih => exact ih.trans (op.permissions s p)

theorem LinkedReplay.keeps_readable {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events t) (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact allowed
  | @step s t routine op events fetched grants tail ih => exact ih (op.readable s p n allowed)

theorem LinkedReplay.keeps_writable {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events t) (p : Addr) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, run.keeps_permission, ih]

theorem LinkedReplay.keeps_fixed {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events t) (p : Addr) (fixed : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t routine op events fetched grants tail ih =>
    have same := op.protected_cell s p grants fixed
    have held : (((op.step s).mem.perm p).w && !((op.step s).mem.perm p).x) = false := by
      rw [op.permissions]
      exact fixed
    exact (ih held).trans same

private theorem map_scan {A : Type} (decodeA : Array UInt8 → Option A) (width : A → Nat) (lift : A → Op)
    (widthEq : ∀ op, (lift op).width = width op) (limit offset : Nat) (bytes : List (Array UInt8)) :
    decodeSequence (fun bytes => (decodeA bytes).map lift) Op.width limit offset bytes =
      (decodeSequence decodeA width limit offset bytes).map (List.map (fun item => (item.1, lift item.2))) := by
  induction bytes generalizing offset with
  | nil => by_cases h : offset = limit <;> simp [decodeSequence, h]
  | cons bytes rest ih =>
    cases parsed : decodeA bytes with
    | none => simp [decodeSequence, parsed, Bind.bind, Option.bind]
    | some op =>
      simp only [decodeSequence, parsed, Option.map_some]
      change (_root_.guard (0 < (lift op).width ∧ (lift op).width = bytes.size) : Option Unit).bind _ =
        _
      rw [widthEq]
      change Option.bind _ _ = (Option.bind (_root_.guard (0 < width op ∧ width op = bytes.size)) _).map _
      cases checked : (_root_.guard (0 < width op ∧ width op = bytes.size) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        rw [ih]
        cases decodeSequence decodeA width limit (offset + width op) rest <;> rfl

private theorem map_offset {A : Type} (decodeA : Array UInt8 → Option A) (width : A → Nat) (lift : A → Op)
    (widthEq : ∀ a, (lift a).width = width a) (limit off : Nat) (bytes : List (Array UInt8)) :
    instructionAt (decodeSequence (fun bytes => (decodeA bytes).map lift) Op.width limit 0 bytes) off =
      (instructionAt (decodeSequence decodeA width limit 0 bytes) off).map lift := by
  rw [map_scan decodeA width lift widthEq]
  cases h : decodeSequence decodeA width limit 0 bytes with
  | none => rfl
  | some items =>
    change ((items.map (fun item => (item.1, lift item.2))).find? (fun item => item.1 == off)).bind
      (fun item => some item.2) = ((items.find? (fun item => item.1 == off)).bind
      (fun item => some item.2)).map lift
    rw [List.find?_map]
    change ((items.find? (fun item => item.1 == off)).map (fun item => (item.1, lift item.2))).bind _ = _
    cases items.find? (fun item => item.1 == off) <;> rfl

def inverseRoutine : Crypto.Kzg.FrInverse.RISCV64.Routine → Routine
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

theorem power_placed (base : Addr) :
    Crypto.Kzg.FrInverse.RISCV64.powerBase (powerAnchor base) = powerBase base :=
  BitVec.sub_add_cancel _ _

theorem routine_placed (base : Addr) (r : Crypto.Kzg.FrInverse.RISCV64.Routine) :
    (inverseRoutine r).address base = r.address (powerAnchor base) := by
  cases r
  · rfl
  · exact (power_placed _).symm
  · change multiplyBase base = Crypto.Kzg.FrInverse.RISCV64.productBase (Crypto.Kzg.FrInverse.RISCV64.powerBase (powerAnchor base))
    rw [power_placed]
    unfold multiplyBase powerBase Crypto.Kzg.FrInverse.RISCV64.productBase
    rw [BitVec.add_assoc]
    rfl

theorem of_power {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : Crypto.Kzg.FrInverse.RISCV64.LinkedReplay (powerAnchor base) s events out) :
    LinkedReplay base s events out := by
  induction path with
  | nil => exact .nil _
  | @step s t r op events fetched grants tail ih =>
    have decoded (off : Nat) : (inverseRoutine r).decode off = (r.decode off).map Op.core := by
      cases r <;> apply map_offset <;> intro op <;> rfl
    have decoder (bytes : Array UInt8) :
        (inverseRoutine r).decodeChunk bytes = (Crypto.Kzg.FrInverse.RISCV64.decodeChunk bytes).map Op.core := by
      cases r <;> rfl
    have fetch : (inverseRoutine r).fetch base s = some (.core op) := by
      unfold Routine.fetch
      rw [routine_placed, decoded]
      change (r.decode (s.pc - r.address (powerAnchor base)).toNat).bind _ = _ at fetched
      cases h : r.decode (s.pc - r.address (powerAnchor base)).toNat with
      | none => simp only [h, Option.bind_none] at fetched; contradiction
      | some q =>
        simp only [h, Option.bind_some] at fetched
        change (some (.core q) : Option Op).bind _ = _
        simp only [Option.bind_some, decoder, Op.width]
        change (Crypto.Kzg.FrInverse.RISCV64.decodeChunk
          (fetchBytes (readCode s.mem) s.pc q.width)).map Op.core = _
        change Crypto.Kzg.FrInverse.RISCV64.decodeChunk
          (fetchBytes (readCode s.mem) s.pc q.width) = some op at fetched
        rw [fetched]
        rfl
    exact .step fetch grants ih

set_option maxRecDepth 8192 in
theorem of_generator {base : Addr} {s out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)}
    (path : Crypto.Poly1305.RISCV64.Replay Crypto.Kzg.FrFromU64.riscvInstructions (fromU64Base base) s ops events out) :
    LinkedReplay base s events out := by
  induction path with
  | nil => exact .nil _
  | @step s t op ops events fetched grants tail ih =>
    have decoded (off : Nat) : Routine.generator.decode off =
        (Crypto.Poly1305.RISCV64.decodeAt Crypto.Kzg.FrFromU64.riscvInstructions off).map embedScalar := by
      unfold Routine.decode Crypto.Poly1305.RISCV64.decodeAt Crypto.Poly1305.RISCV64.decoded
      apply map_offset
      intro
      rfl
    have fetch : Routine.generator.fetch base s = some (embedScalar op) := by
      unfold Routine.fetch
      rw [decoded]
      change ((Crypto.Poly1305.RISCV64.decodeAt Crypto.Kzg.FrFromU64.riscvInstructions
        (s.pc - fromU64Base base).toNat).map embedScalar).bind _ = _
      change (Crypto.Poly1305.RISCV64.decodeAt Crypto.Kzg.FrFromU64.riscvInstructions
        (s.pc - fromU64Base base).toNat).bind _ = _ at fetched
      cases h : Crypto.Poly1305.RISCV64.decodeAt Crypto.Kzg.FrFromU64.riscvInstructions
        (s.pc - fromU64Base base).toNat with
      | none => simp only [h, Option.bind_none] at fetched; contradiction
      | some q =>
        simp only [h, Option.bind_some] at fetched
        change (some (embedScalar q) : Option Op).bind _ = _
        simp only [Option.bind_some, Routine.decodeChunk]
        change (Crypto.Poly1305.RISCV64.decodeChunk (fetchBytes (readCode s.mem) s.pc q.width)).map embedScalar = _
        change Crypto.Poly1305.RISCV64.decodeChunk (fetchBytes (readCode s.mem) s.pc q.width) = some op at fetched
        rw [fetched]
        rfl
    exact .step fetch grants ih

theorem of_product {base : Addr} {s out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (code : LinkedCodeLoaded base s.mem)
    (path : Crypto.Poly1305.RISCV64.Replay Crypto.Kzg.FrMul.riscvInstructions (multiplyBase base) s ops events out) :
    LinkedReplay base s events out := by
  have bytesSame (r : Crypto.Kzg.FrInverse.RISCV64.Routine) : (inverseRoutine r).bytes = r.bytes := by
    cases r <;> rfl
  have old : Crypto.Kzg.FrInverse.RISCV64.LinkedCodeLoaded (powerAnchor base) s.mem := by
    constructor
    · intro r
      rw [← routine_placed base r, ← bytesSame r]
      exact code.bytes (inverseRoutine r)
    · intro r i inside
      rw [← routine_placed base r]
      exact code.readOnly (inverseRoutine r) i (by rwa [bytesSame r])
  have placed : (Crypto.Kzg.FrInverse.RISCV64.Routine.multiply).address (powerAnchor base) = multiplyBase base :=
    (routine_placed base .multiply).symm
  exact of_power (Crypto.Kzg.FrInverse.RISCV64.of_multiply old (placed.symm ▸ path))

end Crypto.Kzg.RootsOfUnity.RISCV64
