import Proofs.Keccak256.X86Call
import Proofs.Keccak256.X86Locality

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (DataByte ObservedByte ReadsAgree MemoryEffect Event platformState)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses)

set_option maxRecDepth 8192

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem decoded_checks :
    (decoded.map fun sites => sites.all fun (offset, i) =>
      locallyModeled i && decide (offset + i.len ≤ byteLength instructions)).getD false = true := by
  decide +kernel

theorem decoded_supported {offset : Nat} {i : Instr} (known : decodeAt offset = some i) :
    locallyModeled i = true ∧ offset + i.len ≤ byteLength instructions := by
  unfold decodeAt instructionAt at known
  obtain ⟨sites, parsed, selecting⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨site, selected, instruction⟩ := Option.bind_eq_some_iff.mp selecting
  have place : site.1 = offset := by simpa using List.find?_some selected
  have op : site.2 = i := Option.some.inj instruction
  have checked := decoded_checks
  rw [parsed] at checked
  have both := List.all_eq_true.mp checked site (List.mem_of_find?_eq_some selected)
  exact by simpa only [place, op, Bool.and_eq_true, decide_eq_true_eq] using both

/-- The data operands are checked against the caller grants. Fetch grants are
derived separately from the recorded image and its instruction boundaries. -/
def DataGranted (authority : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s => (∀ accesses, localAccesses s i = some accesses →
        ∀ a ∈ accesses, ∀ p, DataByte a p →
          canonical p = true ∧ (if a.write then authority.writable p else authority.readable p)) ∧
      DataGranted authority tail (X86.step i s)

theorem data_granted_append (authority : Authority) (s : Cpu) (first second : List Instr) :
    DataGranted authority (first ++ second) s ↔ DataGranted authority first s ∧
      DataGranted authority second (runRoundCode first s) := by
  induction first generalizing s with
  | nil => simp [DataGranted]; rfl
  | cons i rest ih =>
    simp only [List.cons_append, DataGranted, ih, and_assoc]
    rfl

def ImageGrants (authority : Authority) (base : Val) : Prop :=
  ∀ off < byteLength instructions,
    canonical (base + BitVec.ofNat 64 off) = true ∧ authority.executable (base + BitVec.ofNat 64 off) ∧
    ¬ authority.writable (base + BitVec.ofNat 64 off)

theorem AddressPath.execute {base : Val} {cpu : Cpu} {code : List Instr}
    (path : AddressPath base cpu code) (image : loaded base cpu)
    {authority : Authority} (codeGrant : ImageGrants authority base)
    (dataGrant : DataGranted authority code cpu) (direction : cpu.flags.df = false)
    (complete : (runRoundCode code cpu).ms = none) :
    ∃ events, Execution base authority cpu code events (runRoundCode code cpu) := by
  induction path with
  | nil s => exact ⟨[], .nil s⟩
  | @step s offset i tail pc fits identified rest ih =>
    obtain ⟨modeled, extent⟩ := decoded_supported identified
    have live := run_live_before _ s complete
    obtain ⟨accesses, observed⟩ := modeled_accesses i s modeled
    have access := dataGrant.1 accesses observed
    obtain ⟨effect, touched, stored, _⟩ :=
      modeled_memory_effect i s s.mem accesses modeled live direction observed (fun _ _ => rfl)
    have frame (p : Val) (outside : ¬authority.writable p) : (X86.step i s).mem.read p = s.mem.read p := by
      rw [stored]
      apply effect.frame
      intro h
      obtain ⟨a, present, writes, byte⟩ := touched p h
      exact outside (by simpa only [writes, if_true] using (access a present p byte).2)
    have stable : loaded base (X86.step i s) := by
      intro off within
      exact (congrArg UInt8.ofBitVec (frame _ (codeGrant off within).2.2)).trans (image off within)
    have platform := modeled_platform i s modeled live direction
    have df : (X86.step i s).flags.df = false :=
      (congrArg (fun p => p.2.2.2.2.2) platform).trans direction
    obtain ⟨events, stepped⟩ := ih stable dataGrant.2 df complete
    refine ⟨_, .step live (fetch_loaded image pc fits identified) observed ⟨?_, access⟩ stepped⟩
    rintro p ⟨j, within, rfl⟩
    change j < i.len at within
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨(codeGrant (offset + j) (by omega)).1, (codeGrant (offset + j) (by omega)).2.1⟩

def runToReturn (base : Val) : Nat → Cpu → Option Cpu
  | 0, _ => none
  | n + 1, s => do
    guard (s.ms.isNone)
    let op ← fetch base s
    let next := X86.step op s
    guard (next.ms.isNone)
    if op.op = .ret then some next else runToReturn base n next

theorem Execution.live_before {base} {authority} {cpu out} {code} {events}
    (path : Execution base authority cpu code events out) (finish : out.ms = none) : cpu.ms = none := by
  cases path
  · exact finish
  · assumption

theorem Execution.first_return {base : Val} {authority : Authority} {cpu out : Cpu} {code : List Instr}
    {events : List Event} {ret : Instr} (final : ret.op = .ret)
    (path : Execution base authority cpu (code ++ [ret]) events out) (live : out.ms = none)
    (ordinary : code.all (fun i => decide (i.op ≠ .ret)) = true) :
    runToReturn base (code.length + 1) cpu = some out := by
  induction code generalizing cpu events with
  | nil =>
    cases path with
    | step before fetched _ _ rest =>
      cases rest
      simp [runToReturn, before, fetched, live, final]
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ordinary
    cases path with
    | step before fetched observed permit rest =>
      have next := rest.live_before live
      simpa [runToReturn, before, fetched, next, ordinary.1] using ih rest ordinary.2

end Crypto.Keccak256.X86_64
