import Proofs.X25519Invert.RISCV64Fragments
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.RISCV64.Linked

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)

abbrev ExtendedOp := Crypto.X25519.Invert.RISCV64.Op

structure Images (Image : Type) where
  bytes : Image → List (Array UInt8)
  address : Image → Addr
  decoder : Image → Array UInt8 → Option ExtendedOp

variable {Image : Type} {images : Images Image}

def Images.decode (images : Images Image) (r : Image) (off : Nat) : Option ExtendedOp :=
  instructionAt (decodeSequence (images.decoder r) Crypto.X25519.Invert.RISCV64.Op.width (byteLength (images.bytes r)) 0 (images.bytes r)) off

private def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

def Images.fetch (images : Images Image) (r : Image) (s : CPU) : Option ExtendedOp := do
  let op ← images.decode r (s.pc - images.address r).toNat
  (images.decoder r) (fetchBytes (readCode s.mem) s.pc op.width)

structure Loaded (images : Images Image) (m : Crypto.RISCV64.Memory) : Prop where
  bytes : ∀ r : Image, CodeLoaded (readCode m) (images.address r) (images.bytes r)
  readOnly : ∀ (r : Image) (i : Nat), i < byteLength (images.bytes r) →
    let p := m.perm (images.address r + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

theorem Images.decoded_bytes {r : Image} {off : Nat} {op : ExtendedOp}
    (decoded : images.decode r off = some op) : Nonempty (DecodedBytes (images.decoder r) Crypto.X25519.Invert.RISCV64.Op.width (images.bytes r) 0 off op) := by
  unfold decode instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

theorem Images.decode_extent {r : Image} {off : Nat} {op : ExtendedOp} (decoded : images.decode r off = some op) :
    off + op.width ≤ byteLength (images.bytes r) := by
  obtain ⟨site⟩ := images.decoded_bytes decoded
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem Images.fetch_loaded {r : Image} {s : CPU} {off : Nat} {op : ExtendedOp}
    (loaded : Loaded images s.mem) (pc : s.pc = images.address r + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : images.decode r off = some op) : images.fetch r s = some op := by
  have relative : (s.pc - images.address r).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (images.decode r (s.pc - images.address r).toNat).bind
    (fun op => (images.decoder r) (fetchBytes (readCode s.mem) s.pc op.width)) = _
  rw [relative, decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := images.decoded_bytes decoded
  exact site.fetch_code (loaded.bytes r)

theorem Images.fetch_agrees {P : Addr → Prop} {s t : CPU} (r : Image)
    (agree : BorrowAgreement P s t) (code : ∀ i < byteLength (images.bytes r), P (images.address r + BitVec.ofNat 64 i)) :
    images.fetch r s = images.fetch r t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - images.address r).toNat
  change (images.decode r off).bind _ = (images.decode r off).bind _
  cases atSite : images.decode r off with
  | none => rfl
  | some op =>
    have room := images.decode_extent atSite
    simp only [Option.bind_some, fetchBytes]
    apply congrArg (images.decoder r)
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    have inside := List.mem_range.mp member
    have pc : images.address r + BitVec.ofNat 64 off = s.pc := address_reconstruct _ _
    have protectedByte : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ protectedByte))

inductive Replay (images : Images Image) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Replay images s [] s
  | step {s t : CPU} {r : Image} {op : ExtendedOp} {events : List (List Access)}
      (fetched : images.fetch r s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : Replay images (op.step s) events t) :
      Replay images s (op.accesses s :: events) t

theorem Replay.append {s t u : CPU} {a b : List (List Access)}
    (front : Replay images s a t) (back : Replay images t b u) : Replay images s (a ++ b) u := by
  induction front with
  | nil => exact back
  | step fetched grants _ ih => exact .step fetched grants (ih back)

theorem Loaded.after_step {s : CPU} {op : ExtendedOp}
    (code : Loaded images s.mem) (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    Loaded images (op.step s).mem := by
  constructor
  · intro r i inside
    have same := op.protected_cell s (images.address r + BitVec.ofNat 64 i) allowed (code.readOnly r i inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (code.bytes r i inside)
  · intro r i inside
    simpa only [op.permissions] using code.readOnly r i inside

theorem Replay.keeps_code {s t : CPU} {events : List (List Access)}
    (run : Replay images s events t) (code : Loaded images s.mem) : Loaded images t.mem := by
  induction run with
  | nil => exact code
  | step _ allowed _ ih => exact ih (code.after_step allowed)

theorem Replay.borrowed_accesses {s t : CPU} {events : List (List Access)}
    (run : Replay images s events t) {scope : BorrowScope} (authority : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s t r op events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a belongs)
    · exact ih (authority.preserved (op.permissions s)) step later a belongs

inductive Scheduled (images : Images Image) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : Scheduled images schedule tick s [] s
  | step {tick : Nat} {s t : CPU} {r : Image} {op : ExtendedOp} {events : List (List Access)}
      (fetched : images.fetch r (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (tail : Scheduled images schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events t) :
      Scheduled images schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) t

theorem Replay.scheduled {s t u : CPU} {events : List (List Access)}
    (run : Replay images s events u) {P : Addr → Prop} (schedule : MemorySchedule P)
    (tick : Nat) (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (code : ∀ (r : Image) (i : Nat), i < byteLength (images.bytes r) → P (images.address r + BitVec.ofNat 64 i)) :
    ∃ result, Scheduled images schedule tick t events result ∧ BorrowAgreement P u result := by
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
    have memoryFetch := (Images.fetch_agrees (images := images) r before (code r)).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees before protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step memoryFetch allowed remaining, final⟩


open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations execute)

def checkFragment (images : Images Image) (r : Image) : Nat → List ExtendedOp → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (images.decode r off = some op ∧ off % 2 = 0 ∧
      off + op.width ≤ byteLength (images.bytes r) ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment images r (off + op.width) tail

theorem fetch_head (op : ExtendedOp) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | shiftRight => rfl
  | core inner =>
    cases inner with
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl
    | core poly =>
      cases poly with
      | mul | sltu => rfl
      | core ext =>
        cases ext with
        | addImmediateWord => rfl
        | core instr => cases instr <;> rfl

private theorem code_grants_after {bytes : List (Array UInt8)} {base : Addr} {s : CPU}
    (entry : CodeGrants bytes base s) (op : ExtendedOp) : CodeGrants bytes base (op.step s) := by
  have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength bytes)
  exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, permissions] using entry.executable⟩

theorem executable_at {bytes : List (Array UInt8)} {base : Addr} {s : CPU}
    (entry : CodeGrants bytes base s) (off width : Nat) (pc : s.pc = base + BitVec.ofNat 64 off)
    (even : off % 2 = 0) (fit : off + width ≤ byteLength bytes) :
    (Access.fetch s.pc width).permitted s.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := entry.align
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp entry.executable _ (by omega)

theorem fragment_replay {r : Image} {s : CPU} {off : Nat} {ops : List ExtendedOp}
    (checked : checkFragment images r off ops = true)
    (pc : s.pc = images.address r + BitVec.ofNat 64 off) (code : Loaded images s.mem)
    (entry : CodeGrants (images.bytes r) (images.address r) s) (data : DataGrants ops s) :
    Replay images s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, even, fits, bound⟩, linear⟩, rest⟩ := checked
    have read := executable_at entry off op.width pc even fits
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨read, data.1⟩
    have first := Images.fetch_loaded code pc bound parsed
    cases tail with
    | nil => exact .step first grants (.nil _)
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      have after := ih rest moved (code.after_step grants) (code_grants_after entry op) data.2
      exact .step first grants after

theorem Replay.keeps_exec {r : Image} {s t : CPU} {events : List (List Access)}
    (replay : Replay images s events t) (entry : CodeGrants (images.bytes r) (images.address r) s) :
    CodeGrants (images.bytes r) (images.address r) t := by
  induction replay with
  | nil => exact entry
  | step _ _ _ ih => exact ih (code_grants_after entry _)

theorem Replay.keeps_permissions {s t : CPU} {events : List (List Access)}
    (replay : Replay images s events t) : ∀ p, t.mem.perm p = s.mem.perm p := by
  induction replay with
  | nil => intro _; rfl
  | @step s t r op rest _ _ _ ih => exact fun p => (ih p).trans (op.permissions s p)

theorem Replay.keeps_access {s t : CPU} {events : List (List Access)}
    (replay : Replay images s events t) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction replay with
  | nil => exact allowed
  | @step s t r op rest _ _ _ ih =>
    apply ih
    cases op
    · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ s access allowed
    · exact allowed

end Crypto.RISCV64.Linked
