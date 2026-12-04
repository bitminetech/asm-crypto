import Proofs.KzgBitReversal.X86ReplayCore
import Proofs.Poly1305.X86LeafPath
import Proofs.KzgBitReversal.X86Serial

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte MemoryEffect ReadsAgree ObservedByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt x86Instructions off = some i ∧ off + i.len ≤ byteLength x86Instructions ∧
      off < 2 ^ 64) &&
      checkedForm i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail

structure CodeGrants (base : Val) (rights : Authority) : Prop where
  code : ∀ j < byteLength x86Instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ rights.executable (base + BitVec.ofNat 64 j)
  immutable : ∀ p, rights.executable p → ¬rights.writable p

def InstructionGrants (rights : Authority) (i : Instr) (s : Cpu) : Prop :=
  ∃ data, localAccesses s i = some data ∧
    ∀ a ∈ data, ∀ p, DataByte a p → canonical p = true ∧ (if a.write then rights.writable p else rights.readable p)

def DataGrants (rights : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s => InstructionGrants rights i s ∧ DataGrants rights tail (step i s)

theorem grants_append (authority : Authority) (front rest : List Instr) (s : Cpu) :
    DataGrants authority (front ++ rest) s ↔
      DataGrants authority front s ∧ DataGrants authority rest (execute front s) := by
  induction front generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i tail ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

private theorem before_live (s : Cpu) (i : Instr) (active : (step i s).ms = none) : s.ms = none := by
  cases h : s.ms with
  | none => rfl
  | some f => simp [step, Cpu.stopped, h] at active

theorem earlier_live (code : List Instr) (s : Cpu) (after : (execute code s).ms = none) :
    s.ms = none := by
  induction code generalizing s with
  | nil => exact after
  | cons i tail ih => exact before_live s i (ih (step i s) after)

theorem linear_pc (i : Instr) (s : Cpu) (form : LocalForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | ordinary known => exact known.next_pc live after linear
  | scanBit he =>
    subst i
    simp (config := {decide := true}) [bsr, step, Cpu.stopped, live, bitcntEncodable,
      Cpu.readOperand, bitScanStep, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg]
    split <;> rfl

theorem keeps_code_step {base : Val} {authority : Authority} {s : Cpu} {i : Instr} {data : List DataAccess}
    (image : loaded x86Instructions base s) (entry : CodeGrants base authority)
    (form : LocalForm i) (live : s.ms = none) (observed : localAccesses s i = some data)
    (rights : PermittedAccesses authority s i data) : loaded x86Instructions base (step i s) := by
  obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
  intro j inside
  let addr := base + BitVec.ofNat 64 j
  have noStore : ¬effect.touches addr := by
    intro hit
    obtain ⟨access, recorded, writes, atByte⟩ := touched _ hit
    have allowed := (rights.2 access recorded addr atByte).2
    exact entry.immutable addr (entry.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read addr) = _
  rw [memory, effect.frame _ _ noStore]
  exact image j inside

theorem keeps_code {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Crypto.X86_64.Event}
    (run : Replay x86Instructions base authority s code events t)
    (image : loaded x86Instructions base s) (entry : CodeGrants base authority) :
    loaded x86Instructions base t := by
  induction run with
  | nil => exact image
  | step live _ form observed go _ ih => exact ih (keeps_code_step image entry form live observed go)

set_option maxRecDepth 8192 in
theorem fragment_replay {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {code : List Instr}
    (check : checkFragment off code = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded x86Instructions base s) (entry : CodeGrants base authority)
    (grants : DataGrants authority code s) (done : (execute code s).ms = none) :
    ∃ events, Replay x86Instructions base authority s code events (execute code s) := by
  induction code generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨parsed, size, bound⟩, supported⟩, linear⟩, rest⟩ := check
    have live := earlier_live (i :: tail) s done
    obtain ⟨⟨data, observed, access⟩, later⟩ := grants
    have rights : PermittedAccesses authority s i data := by
      refine ⟨?_, access⟩
      rintro _ ⟨j, hj, rfl⟩
      change j < i.len at hj
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have shape : LocalForm i := by
      simp only [checkedForm, Bool.or_eq_true, decide_eq_true_eq] at supported
      exact supported.elim (fun h => .ordinary (Crypto.Poly1305.X86_64.operation_checked h)) .scanBit
    have fetched := fetch_loaded image pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step live fetched shape observed rights (.nil _)⟩
    | cons j tail =>
      have advanced := earlier_live (j :: tail) (step i s) done
      have nextPC := linear_pc i s shape live advanced (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨_, back⟩ := ih rest nextPC (keeps_code_step image entry shape live observed rights) later done
      exact ⟨_, .step live fetched shape observed rights back⟩

end Crypto.KzgBitReversal.X86_64
