import Proofs.X25519.X86TopStep
import Proofs.X25519Mul.X86Public

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte linear)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority LocalForm localAccesses
  execute_live_before operation_checked operationChecked)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.Freeze.X86_64 (btr63)

inductive LinearForm (i : Instr) : Prop where
  | standard (form : LocalForm i) (straight : linear i = true)
  | extra (form : ExtraForm i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem extra_pc {i : Instr} (form : ExtraForm i) (s : Cpu) (live : s.ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form
  all_goals
    simp (config := {decide := true}) [setHigh, btr63, shiftLimb, negateMask, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Value.trunc, Value.writeView, Flags.shiftCount]
  all_goals (first | rfl | split <;> rfl)

theorem LinearForm.next_pc {i : Instr} (form : LinearForm i) (s : Cpu)
    (live : s.ms = none) (awake : (step i s).ms = none) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | standard kind straight => exact kind.next_pc live awake straight
  | extra kind => exact extra_pc kind s live

private theorem LinearForm.effect {i : Instr} (form : LinearForm i) (s : Cpu)
    {data : List DataAccess} (live : s.ms = none) (observed : siteAccesses s i = some data) :
    SafeEffect s i data := by
  cases form with
  | extra kind =>
    have same := Option.some.inj ((extra_accesses kind s).symm.trans observed)
    rw [← same]
    exact extra_effect kind s live
  | standard kind _ =>
    have read : localAccesses s i = some data := by
      unfold siteAccesses at observed
      cases seen : localAccesses s i with
      | some values => simpa only [seen, Option.orElse_some] using observed
      | none =>
        rw [seen] at observed
        change (none : Option (List DataAccess)).orElse _ = some data at observed
        cases kind with
        | scalar allowed =>
          obtain ⟨shape, eq⟩ := allowed
          rcases i with ⟨op, len⟩
          change op = shape.op at eq
          subst op
          cases shape <;> cases observed
        | conditional _ _ _ eq | multiply _ _ eq | multiplyLow _ _ _ _ eq | multiplyMemory _ _ _ eq =>
          subst i
          cases observed
    exact local_effect kind live read

def OperandGrants (a : Authority) (ops : List Instr) (s : Cpu) : Prop :=
  match ops with
  | [] => True
  | i :: rest =>
    (∃ data, siteAccesses s i = some data ∧
      ∀ e ∈ data, ∀ p, DataByte e p → canonical p = true ∧
        (if e.write then a.writable p else a.readable p)) ∧ OperandGrants a rest (step i s)

def straightEvents (ops : List Instr) (s : Cpu) : List Event :=
  match ops with
  | [] => []
  | i :: tail => (s.rip, i, (siteAccesses s i).getD []) :: straightEvents tail (step i s)

theorem straight_event_count (ops : List Instr) (s : Cpu) : (straightEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [straightEvents, List.length_cons, ih]


theorem straightEvents_append (one two : List Instr) (s : Cpu) :
    straightEvents (one ++ two) s = straightEvents one s ++ straightEvents two (execute one s) := by
  induction one generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, straightEvents, ih]
    rfl

theorem pure_straight_events {s t : Cpu} {ops : List Instr}
    (pc : s.rip = t.rip) (activeS : (execute ops s).ms = none) (activeT : (execute ops t).ms = none)
    (forms : ∀ i ∈ ops, LinearForm i) (empty : ∀ i ∈ ops, ∀ cpu, siteAccesses cpu i = some []) :
    straightEvents ops s = straightEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    have scalar := forms op List.mem_cons_self
    have startS := execute_live_before (op :: rest) s activeS
    have startT := execute_live_before (op :: rest) t activeT
    have nextS := execute_live_before rest (step op s) activeS
    have nextT := execute_live_before rest (step op t) activeT
    have same : (step op s).rip = (step op t).rip := by
      rw [scalar.next_pc s startS nextS, scalar.next_pc t startT nextT, pc]
    have tail := ih same activeS activeT (fun i h => forms i (List.mem_cons_of_mem _ h))
      (fun i h => empty i (List.mem_cons_of_mem _ h))
    simp only [straightEvents, empty op List.mem_cons_self, Option.getD_some, pc, tail]


theorem OperandGrants.append (a : Authority) (one two : List Instr) (s : Cpu) :
    OperandGrants a (one ++ two) s ↔ OperandGrants a one s ∧ OperandGrants a two (execute one s) := by
  induction one generalizing s with
  | nil => simp [OperandGrants, execute]
  | cons i tail ih =>
    simp only [List.cons_append, OperandGrants, execute, List.foldl_cons, ih, and_assoc]

theorem step_keeps_code {a : Authority} {s : Cpu} {i : Instr} {data : List DataAccess}
    (effect : SafeEffect s i data) (grants : ∀ e ∈ data, ∀ p, DataByte e p →
      canonical p = true ∧ (if e.write then a.writable p else a.readable p))
    {base : Val} {bytes : List (Array UInt8)} (rights : CodeAuthority bytes base a)
    (loadedBefore : loaded bytes base s) : loaded bytes base (step i s) := by
  obtain ⟨store, touch, mem, _⟩ := effect.2 s.mem (fun _ _ => rfl)
  intro j hj
  let p := base + BitVec.ofNat 64 j
  have permitted := (rights.code j hj).2
  have notWrite : ¬store.touches p := by
    intro hit
    obtain ⟨access, member, write, byte⟩ := touch p hit
    have allowed := (grants access member p byte).2
    exact rights.separate p permitted (by simpa only [write, if_true] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [mem, store.frame _ _ notWrite]
  exact loadedBefore j hj

theorem NativeReplay.keeps_code {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {events : List Event} (path : NativeReplay base scope a s events out)
    {address : Val} {bytes : List (Array UInt8)} (rights : CodeAuthority bytes address a)
    (loadedBefore : loaded bytes address s) : loaded bytes address out := by
  induction path with
  | nil => exact loadedBefore
  | cons head _ rest => exact rest (step_keeps_code head.overlay head.grants.2 rights loadedBefore)


set_option maxRecDepth 8192 in
theorem run_linear {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu}
    {offset : Nat} {ops : List Instr} (pc : s.rip = base + BitVec.ofNat 64 offset)
    (fit : offset + codeLength ops < 2 ^ 64) (decode : checkSetup offset ops = true)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (form : ∀ i ∈ ops, LinearForm i) (grants : OperandGrants a ops s)
    (alive : (execute ops s).ms = none) :
    NativeReplay base scope a s (straightEvents ops s) (execute ops s) := by
  induction ops generalizing s offset with
  | nil => exact .nil _
  | cons i rest ih =>
    have part : (decide (decodeAt offset = some i) && checkSetup (offset + i.len) rest) = true := decode
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp part
    have parsed : decodeAt offset = some i := of_decide_eq_true head
    obtain ⟨⟨events, observed, permission⟩, later⟩ := grants
    have active := execute_live_before (i :: rest) s alive
    have next := execute_live_before rest (step i s) alive
    have kind := form i List.mem_cons_self
    have effect := kind.effect s active observed
    have width : codeLength (i :: rest) = i.len + codeLength rest := rfl
    have current := main_step pc (by omega) parsed code held rights active observed effect permission
    have advanced : (step i s).rip = base + BitVec.ofNat 64 (offset + i.len) := by
      rw [kind.next_pc s active next, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have coding := step_keeps_code effect permission rights code
    have restPath := ih advanced (by omega) tail coding (fun j hit => form j (List.mem_cons_of_mem i hit)) later alive
    simpa only [straightEvents, observed, Option.getD_some] using current.append restPath

end Crypto.X25519.Ladder.X86_64
