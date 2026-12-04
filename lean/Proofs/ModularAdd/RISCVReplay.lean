import Proofs.ModularAdd.RISCVEffects
import Proofs.AES128CTR.RISCV64Fragments
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.P256.ModAdd.RISCV64.Linked

open Crypto.P256.ModAdd.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk DataGrants observations observations_length)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt DecodedBytes decodedBytes)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.RISCV64 (CPU Addr Memory Access BorrowAgreement MemorySchedule memoryEvent)

def decodeAt (bytes : List (Array UInt8)) (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength bytes) 0 bytes) off

private def readCode (m : Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

def fetch (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Option Op := do
  let op ← decodeAt bytes (s.pc - base).toNat
  decodeChunk (fetchBytes (readCode s.mem) s.pc op.width)

abbrev Loaded (bytes : List (Array UInt8)) (base : Addr) (m : Memory) : Prop := CodeLoaded (readCode m) base bytes

theorem decoded_bytes {bytes : List (Array UInt8)} {off : Nat} {op : Op} (decoded : decodeAt bytes off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width bytes 0 off op) := by
  unfold decodeAt instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have site : entry = (off, op) := Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  exact decodedBytes scanned present

private theorem decode_extent {bytes : List (Array UInt8)} {off : Nat} {op : Op} (decoded : decodeAt bytes off = some op) :
    off + op.width ≤ byteLength bytes := by
  obtain ⟨site⟩ := decoded_bytes decoded
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  rw [start, ← site.size]
  simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
  omega

theorem fetch_loaded {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (image : Loaded bytes base s.mem) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (decoded : decodeAt bytes off = some op) : fetch bytes base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch
  rw [relative]
  change (decodeAt bytes off).bind (fun i => decodeChunk (fetchBytes (readCode s.mem) s.pc i.width)) = _
  rw [decoded, Option.bind_some, pc]
  obtain ⟨site⟩ := decoded_bytes decoded
  exact site.fetch_code image

private theorem fetch_agrees {bytes : List (Array UInt8)} {P : Addr → Prop} {s t : CPU} (base : Addr)
    (agree : BorrowAgreement P s t) (image : ∀ i < byteLength bytes, P (base + BitVec.ofNat 64 i)) :
    fetch bytes base s = fetch bytes base t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - base).toNat
  change (decodeAt bytes off).bind _ = (decodeAt bytes off).bind _
  cases atSite : decodeAt bytes off with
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
    have held : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ held))

theorem fetch_instruction {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : Op} (image : Loaded bytes base s.mem)
    (fetched : fetch bytes base s = some op) : decodeAt bytes (s.pc - base).toNat = some op := by
  let off := (s.pc - base).toNat
  cases h : decodeAt bytes off with
  | none =>
    change (decodeAt bytes off).bind (fun i => decodeChunk (fetchBytes (readCode s.mem) s.pc i.width)) = some op at fetched
    simp [h] at fetched
  | some expected =>
    have pc : s.pc = base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    exact (fetch_loaded image pc (BitVec.isLt _) h).symm.trans fetched

inductive Replay (bytes : List (Array UInt8)) (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Replay bytes base s [] s
  | step {s out : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetch bytes base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : Replay bytes base (op.step s) events out) : Replay bytes base s (op.accesses s :: events) out

inductive Scheduled (bytes : List (Array UInt8)) (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : Scheduled bytes base schedule tick s [] s
  | step {tick : Nat} {s out : CPU} {op : Op} {events : List (List Access)}
      (fetched : fetch bytes base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all (Access.permitted (schedule.advance tick s)) = true)
      (tail : Scheduled bytes base schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events out) :
      Scheduled bytes base schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) out

theorem Replay.borrowed_accesses {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {trace : List (List Access)}
    (run : Replay bytes base s trace t) {scope : BorrowScope} (authority : ScopedPermissions scope s.mem) :
    ∀ step ∈ trace, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s t op events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a belongs)
    · exact ih (authority.preserved (op.permissions s)) step later a belongs

theorem Replay.scheduled {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU} {trace : List (List Access)}
    (run : Replay bytes base s trace u) {P : Addr → Prop} (schedule : MemorySchedule P)
    (tick : Nat) (agreement : BorrowAgreement P s t) (within : ∀ e ∈ trace, ∀ a ∈ e, a.Within P)
    (code : ∀ i < byteLength bytes, P (base + BitVec.ofNat 64 i)) :
    ∃ result, Scheduled bytes base schedule tick t trace result ∧ BorrowAgreement P u result := by
  induction run generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s u op events fetched grants _ ih =>
    let live := t.write (schedule.advance tick t)
    have before : BorrowAgreement P s live := agreement.trans ⟨rfl, rfl, schedule.preserves tick t⟩
    have observed := op.accesses_agree before
    have protectedAccess (a : Access) (hit : a ∈ op.accesses s) : a.Within P := within _ List.mem_cons_self a hit
    have allowed : (op.accesses live).all (Access.permitted live.mem) = true := by
      rw [← observed]
      apply List.all_eq_true.mpr
      intro a hit
      rw [← a.permitted_agrees s.mem live.mem P before.memory (protectedAccess a hit)]
      exact List.all_eq_true.mp grants a hit
    have memoryFetch := (fetch_agrees base before code).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees before protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step memoryFetch allowed remaining, final⟩

def checkFragment (bytes : List (Array UInt8)) : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt bytes off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && checkFragment bytes (off + op.width) tail

private theorem fetch_head (op : Op) (s : CPU) : op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op => cases op <;> rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

private theorem take_step {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : Op}
    (text : CodeGrants bytes base s) (image : Loaded bytes base s.mem)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    CodeGrants bytes base (op.step s) ∧ Loaded bytes base (op.step s).mem := by
  have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength bytes)
  refine ⟨⟨text.align, by simpa only [Arm64.Memory.canExec, keep] using text.executable⟩, ?_⟩
  intro i fits
  have enabled := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp text.executable i fits
  have same := op.protected_cell s (base + BitVec.ofNat 64 i) grants (by simp [enabled])
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (image i fits)

theorem fragment_replay {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment bytes off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : Loaded bytes base s.mem) (entry : CodeGrants bytes base s) (data : DataGrants ops s) :
    Replay bytes base s (observations ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨decoded, even, range, bound⟩, linear⟩, rest⟩ := checked
    have text := executableAt entry off op.width pc even range
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨text, data.1⟩
    have first := fetch_loaded image pc bound decoded
    cases tail with
    | nil => exact .step first grants (.nil _)
    | cons next back =>
      have moved := op.linear_pc (by simpa using linear) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      obtain ⟨nextEntry, nextImage⟩ := take_step entry image grants
      exact .step first grants (ih rest moved nextImage nextEntry data.2)

end Crypto.P256.ModAdd.RISCV64.Linked
