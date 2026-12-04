import Proofs.Poly1305.X86LeafPath
import Proofs.Poly1305.X86BlockLoop

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def scalarShape : (op : Op) → Option {shape : ScalarForm // op = shape.op}
  | .mov w dst src => some ⟨.mov w dst src, rfl⟩
  | .movx .zero w .b dst src => some ⟨.zeroExtendByte w dst src, rfl⟩
  | .lea w dst src => some ⟨.lea w dst src, rfl⟩
  | .push .q (.reg src false) => some ⟨.push src, rfl⟩
  | .pop .q (.reg dst false) => some ⟨.pop dst, rfl⟩
  | .bin k w dst src => some ⟨.bin k w dst src, rfl⟩
  | .un .inc w dst => some ⟨.count true w dst, rfl⟩
  | .shift .shr w dst (.imm8 k) => some ⟨.shr w dst k, rfl⟩
  | .jmp (.rel d) => some ⟨.jump d, rfl⟩
  | .jcc c d => some ⟨.branch c d, rfl⟩
  | .ret => some ⟨.ret, rfl⟩
  | _ => none

def operationChecked (op : Op) : Bool :=
  match op with
  | .muldiv .mul .q (.reg _ false) | .imulr .q _ (.reg _ false) _ => true
  | .muldiv .mul .q (.mem ea) => !(Operand.mem ea).locked
  | _ => (scalarShape op).isSome

theorem operation_checked {i : Instr} (check : operationChecked i.op = true) : LocalForm i := by
  obtain ⟨op, len⟩ := i
  change operationChecked op = true at check
  unfold operationChecked at check
  split at check
  · exact .multiply _ _ rfl
  · exact .multiplyLow _ _ _ _ rfl
  · exact .multiplyMemory _ _ (by simpa using check) rfl
  · have ⟨⟨form, shape⟩, _⟩ := Option.isSome_iff_exists.mp check
    exact .scalar ⟨form, shape⟩

structure CodeAuthority (bytes : List (Array UInt8)) (base : Val) (access : Authority) : Prop where
  code : ∀ i < byteLength bytes,
    canonical (base + BitVec.ofNat 64 i) = true ∧ access.executable (base + BitVec.ofNat 64 i)
  separate : ∀ p, access.executable p → ¬access.writable p

def DataGrants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, localAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ DataGrants access tail (step i s)

theorem data_grants_append (access : Authority) (a b : List Instr) (s : Cpu) :
    DataGrants access (a ++ b) s ↔ DataGrants access a s ∧ DataGrants access b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i as ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

def checkFragment (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt bytes off = some i ∧ off + i.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      operationChecked i.op && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment bytes (off + i.len) tail

private theorem live_before_step (i : Instr) (s : Cpu) (live : (step i s).ms = none) : s.ms = none := by
  cases wake : s.ms with
  | none => rfl
  | some status =>
    have stuck : s.stopped = true := by simp [Cpu.stopped, wake]
    rw [step, if_pos stuck, wake] at live
    contradiction

theorem execute_live_before (ops : List Instr) (s : Cpu) (running : (execute ops s).ms = none) :
    s.ms = none := by
  induction ops generalizing s with
  | nil => exact running
  | cons i tail ih => exact live_before_step i s (ih (step i s) running)

private theorem preserve_code {bytes : List (Array UInt8)} {base : Val} {access : Authority}
    {i : Instr} {s : Cpu} {seen : List DataAccess} (entry : CodeAuthority bytes base access)
    (code : loaded bytes base s) (form : LocalForm i) (live : s.ms = none)
    (observed : localAccesses s i = some seen) (permitted : PermittedAccesses access s i seen) :
    loaded bytes base (step i s) := by
  obtain ⟨effect, touch, memory, _⟩ := local_memory_effect i s s.mem seen form live observed (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have noStore : ¬effect.touches p := by
    intro hit
    obtain ⟨a, present, writes, inAccess⟩ := touch p hit
    have allowed := (permitted.2 a present p inAccess).2
    exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ noStore]
  exact code j inside

theorem fragment_replay {bytes : List (Array UInt8)} {base : Val} {access : Authority}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : checkFragment bytes off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded bytes base s)
    (entry : CodeAuthority bytes base access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, Replay bytes base access s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have form : LocalForm i := operation_checked shape
    have fetched := fetch_loaded code pc bound decoded
    cases tail with
    | nil => exact ⟨_, .step current fetched form observed allowed (.nil _)⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay⟩ := ih rest nextPC (preserve_code entry code form current observed allowed) remaining live
      exact ⟨_, .step current fetched form observed allowed replay⟩

theorem Replay.keeps_code {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (replay : Replay bytes base access s ops events t)
    (entry : CodeAuthority bytes base access) (code : loaded bytes base s) : loaded bytes base t := by
  induction replay with
  | nil => exact code
  | step live _ form observed grants _ ih => exact ih (preserve_code entry code form live observed grants)

theorem Replay.append {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t out : Cpu}
    {a b : List Instr} {x y : List Event} (front : Replay bytes base access s a x t)
    (back : Replay bytes base access t b y out) : Replay bytes base access s (a ++ b) (x ++ y) out := by
  induction front with
  | nil => exact back
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih back)

end Crypto.Poly1305.X86_64
