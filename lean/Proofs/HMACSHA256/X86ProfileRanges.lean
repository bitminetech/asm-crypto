import Proofs.HMACSHA256.X86Ranges
import Proofs.HMACSHA256.X86Platform

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)

/-- The routine parameter fixes the exact mapped bytes used at every fetch. -/
inductive ProfileRoutineSteps (r : Routine) (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : ProfileRoutineSteps r base authority s [] s
  | cons {s out : Cpu} {i : Instr} {accesses : List DataAccess} {events : List Event}
      (fetched : r.fetch (decodeAt r) Instr.len base s.rip s.mem.read = some i)
      (known : LocalInstruction i) (live : s.ms = none) (direction : s.flags.df = false)
      (reported : localAccesses s i = some accesses)
      (permitted : PermittedAccesses authority s i accesses)
      (tail : ProfileRoutineSteps r base authority (step i s) events out) :
      ProfileRoutineSteps r base authority s ((s.rip, i, accesses) :: events) out

theorem ProfileRoutineSteps.append {r base authority s mid out a b}
    (first : ProfileRoutineSteps r base authority s a mid) (last : ProfileRoutineSteps r base authority mid b out) :
    ProfileRoutineSteps r base authority s (a ++ b) out := by
  induction first with
  | nil => exact last
  | cons fetch known live direction report allowed _ ih =>
    exact .cons fetch known live direction report allowed (ih last)

private theorem profile_instruction_keeps_code {r : Routine} {base : Val} {authority : Authority}
    {s : Cpu} {i : Instr} {accesses : List DataAccess}
    (code : r.Loaded base s.mem.read)
    (readonly : ∀ j < r.image.size, ¬ authority.writable (base + BitVec.ofNat 64 j))
    (known : LocalInstruction i) (live : s.ms = none) (direction : s.flags.df = false)
    (reported : localAccesses s i = some accesses) (rights : PermittedAccesses authority s i accesses) :
    r.Loaded base (step i s).mem.read := by
  intro j hj
  obtain ⟨patch, written, memory, _⟩ := local_memory_effect i s s.mem accesses known live direction reported (fun _ _ => rfl)
  rw [memory]
  refine (patch.frame _ _ (fun write => ?_)).trans (code j hj)
  obtain ⟨a, member, kind, touched⟩ := written _ write
  have permit := (rights.2 a member _ touched).2
  exact readonly j hj (by simpa only [kind, if_true] using permit)

theorem ProfileRoutineSteps.keeps_code {r base authority s out events}
    (run : ProfileRoutineSteps r base authority s events out) (code : r.Loaded base s.mem.read)
    (readonly : ∀ j < r.image.size, ¬ authority.writable (base + BitVec.ofNat 64 j)) :
    r.Loaded base out.mem.read := by
  induction run with
  | nil => exact code
  | cons _ known live direction reported permitted _ ih =>
    exact ih (profile_instruction_keeps_code code readonly known live direction reported permitted)

theorem profile_ready_range_executes (r : Routine) (base : Val) (authority : Authority) (off : Nat) (s : Cpu)
    (ops : List Instr) (baseEq : routineAddress base r = base) (code : r.Loaded base s.mem.read)
    (readonly : ∀ j < r.image.size, ¬ authority.writable (base + BitVec.ofNat 64 j))
    (ready : RangeReady r base authority off s ops) :
    ProfileRoutineSteps r base authority s (rangeEvents ops s) (X86.run ops s) := by
  induction ops generalizing off s with
  | nil => exact .nil s
  | cons i tail ih =>
    obtain ⟨pc, addressable, decoded, positive, within, known, live, direction, ⟨accesses, reported, rights⟩, rest⟩ := ready
    rw [baseEq] at pc
    have fetch := r.fetch_at _ _ _ _ _ _ _ code pc addressable decoded positive within
    have next := ih (off + i.len) (step i s)
      (profile_instruction_keeps_code code readonly known live direction reported rights) rest
    simpa only [rangeEvents, reported, Option.getD_some] using
      ProfileRoutineSteps.cons fetch known live direction reported rights next

theorem RangeReady.rebind {old current : Routine} {oldBase base : Val} {authority : Authority}
    {off count : Nat} {s : Cpu} {ops : List Instr}
    (ready : RangeReady old oldBase authority off s ops)
    (address : routineAddress oldBase old = routineAddress base current)
    (imageLength : old.image.size = current.image.size)
    (decode : decodeRange current off count = some ops) :
    RangeReady current base authority off s ops := by
  induction ops generalizing s off count with
  | nil => trivial
  | cons i tail ih =>
    cases count with
    | zero => simp [decodeRange] at decode
    | succ count =>
      obtain ⟨pc, addressable, _, positive, within, known, live, direction, rights, rest⟩ := ready
      obtain ⟨head, suffix⟩ := decode_range_cons decode
      exact ⟨pc.trans (by rw [address]), addressable, head, positive, imageLength ▸ within,
        known, live, direction, rights, ih rest suffix⟩

theorem profile_repeat_executes {r : Routine} {base : Val} {authority : Authority} {off count : Nat}
    {start : Cpu} {i : Instr} (states : Nat → Cpu) (data : Nat → List DataAccess)
    (starts : states 0 = start)
    (advances : ∀ j ≤ count, states (j + 1) = step i (states j))
    (observe : ∀ j ≤ count, localAccesses (states j) i = some (data j))
    (publicPC : ∀ j ≤ count, (states j).rip = start.rip)
    (live : ∀ j ≤ count, (states j).ms = none)
    (direction : ∀ j ≤ count, (states j).flags.df = false)
    (runAt : start.rip = base + BitVec.ofNat 64 off) (known : LocalInstruction i)
    (bounds : off < 2 ^ 64 ∧ 0 < i.len ∧ off + i.len ≤ r.image.size)
    (decoded : decodeAt r off = some i) (loaded : r.Loaded base start.mem.read)
    (readonly : ∀ j < r.image.size, ¬ authority.writable (base + BitVec.ofNat 64 j))
    (exec : ∀ p, DataByte ⟨false, start.rip, i.len⟩ p → canonical p = true ∧ authority.executable p)
    (rights : ∀ j ≤ count, ∀ a ∈ data j, ∀ p, DataByte a p → canonical p = true ∧
      if a.write then authority.writable p else authority.readable p) :
    ProfileRoutineSteps r base authority start
      ((List.range (count + 1)).map (fun j => (start.rip, i, data j))) (states (count + 1)) := by
  suffices ∀ n ≤ count + 1, ProfileRoutineSteps r base authority start
      ((List.range n).map (fun j => (start.rip, i, data j))) (states n) from this _ (Nat.le_refl _)
  intro n bounded
  induction n with
  | zero => simpa only [starts, List.range_zero, List.map_nil] using
      (ProfileRoutineSteps.nil (r := r) (base := base) (authority := authority) start)
  | succ j ih =>
    have jBound : j ≤ count := by omega
    have earlier := ih (by omega)
    have atPC := publicPC j jBound
    have permissions : PermittedAccesses authority (states j) i (data j) :=
      ⟨fun p h => exec p (atPC ▸ h), rights j jBound⟩
    have bytes := r.fetch_at _ _ _ _ _ _ _ (earlier.keeps_code loaded readonly)
      (atPC.trans runAt) bounds.1 decoded bounds.2.1 bounds.2.2
    have one : ProfileRoutineSteps r base authority (states j)
        [((states j).rip, i, data j)] (step i (states j)) :=
      .cons bytes known (live j jBound) (direction j jBound) (observe j jBound) permissions (.nil _)
    rw [atPC, ← advances j jBound] at one
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact earlier.append one

theorem ProfileRoutineSteps.platform {r base authority s out events}
    (run : ProfileRoutineSteps r base authority s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | cons _ known live direction _ _ _ ih =>
    exact ih.trans (local_instruction_platform _ _ known live direction)

end Crypto.HMACSHA256.X86_64
