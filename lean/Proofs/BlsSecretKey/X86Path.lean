import Proofs.BlsSecretKey.X86Contract
import Proofs.BlsSecretKey.X86Trace

namespace Crypto.BlsSecretKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.FrFromBytes.X86_64 (DataGrants)
open Crypto.Kzg.FrFromDigest.X86_64 (observe observe_append fromAddresses slot grants_of_observes)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (DataByte Event platformState)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsFpNeg.X86_64 (localAccesses LocalForm)

def prefixEvents (base key : Val) : List Event :=
  entryEvents base key ++ fromAddresses combine (base + 27#64) [[], [], [], []] ++
    comparisonEvents base ++ fromAddresses test (base + 0x4c#64) [[], [], []]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem entry_observations {base : Val} (c : Invocation base) :
    observe prefixCode c.cpu = some (prefixEvents base (c.cpu.regs.get .rdi)) := by
  let a := execute loadKey c.cpu
  let b := execute combine a
  let d := execute compare b
  have initial := loaded_key c.cpu c.live
  have aliveA : a.ms = none := initial.live.trans c.live
  have pcA : a.rip = base + 27#64 := initial.pc.trans (congrArg (· + 27#64) c.entry)
  obtain ⟨_, _, _, pcB, liveB⟩ := combine_effect a aliveA
  have pcB' : b.rip = base + 0x27#64 := by
    rw [show b.rip = a.rip + 12#64 from pcB, pcA, BitVec.add_assoc]
    rfl
  have cmp := compared b base pcB' liveB
  have regroup : prefixCode = loadKey ++ (combine ++ (compare ++ test)) := by
    simp only [prefixCode, List.append_assoc]
  rw [regroup, observe_append, observe_load _ c.live,
    observe_append combine, observe_combine a aliveA, observe_append compare,
    observe_comparison b base pcB' liveB, observe_test d cmp.live]
  have pcD : d.rip = base + 0x4c#64 := cmp.pc
  simp only [prefixEvents, pcA, pcD, c.entry, List.append_assoc]
  rfl

private theorem in_window {rights : Authority} {region : Region} {write : Bool}
    (valid : region.Valid) (allow : ∀ p, region.Contains p →
      canonical p = true ∧ (if write then rights.writable p else rights.readable p))
    (off : Nat) (fit : off + 8 ≤ region.bytes) :
    ∀ p, DataByte ⟨write, region.base + BitVec.ofNat 64 off, 8⟩ p →
      canonical p = true ∧ (if write then rights.writable p else rights.readable p) := by
  rintro _ ⟨i, bound, rfl⟩
  change i < 8 at bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allow _ (caller_region_contains_offset _ valid _ (by omega))

private theorem prefix_grants {base : Val} (c : Invocation base) : DataGrants c.authority prefixCode c.cpu := by
  apply grants_of_observes (entry_observations c)
  intro event occurs access atEvent p hit
  have input (n : Nat) (fits : n + 8 ≤ 32) :=
    in_window (write := false) (region := keyRegion c.cpu) c.inputExtent c.input n fits
  have table (n : Nat) (fits : n + 8 ≤ 32) :=
    in_window (write := false) (region := tableRegion base) c.tableExtent c.constants n fits
  simp only [prefixEvents, entryEvents, comparisonEvents, loadKey, loadLimb, compare, combine, test,
    fromAddresses, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at occurs
  rcases occurs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst event
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at atEvent
  all_goals subst access
  · exact input 24 (by decide) p hit
  · exact input 16 (by decide) p hit
  · exact input 8 (by decide) p hit
  · exact input 0 (by decide) p (by simpa [keyRegion] using hit)
  · exact table 0 (by decide) p (by simpa [tableRegion] using hit)
  · exact table 8 (by decide) p hit
  · exact table 16 (by decide) p hit
  · exact table 24 (by decide) p hit

private theorem grants_equiv (rights : Authority) (ops : List Instr) (s : Cpu) :
    DataGrants rights ops s ↔ Crypto.Kzg.FrFromDigest.X86_64.DataGrants rights ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [DataGrants, Crypto.Kzg.FrFromDigest.X86_64.DataGrants, ih]

private theorem return_grants {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (output : s.regs.get .rsi = c.cpu.regs.get .rsi) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp)
    (accept : Bool) : DataGrants c.authority (if accept then success else X86_64.failure) s := by
  rw [grants_equiv]
  apply grants_of_observes (observe_return s live accept)
  have write (n : Nat) (fits : n + 8 ≤ 32) :=
    in_window (write := true) (region := resultRegion c.cpu) c.outputExtent c.writable n fits
  have link := in_window (write := false) (region := linkRegion c.cpu) c.returnExtent c.returnRead 0 (Nat.le_refl 8)
  intro event occurs access atEvent p hit
  rw [output, stack] at occurs
  cases accept
  · simp only [returnEvents, Bool.false_eq_true, if_false, X86_64.failure, fromAddresses,
      List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with h | h <;> subst event
    all_goals simp only [List.mem_singleton, List.not_mem_nil] at atEvent
    subst access
    exact link p (by simpa [linkRegion] using hit)
  · simp only [returnEvents, if_true, success, fromAddresses, List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with h | h | h | h | h | h <;> subst event
    all_goals simp only [List.mem_singleton, List.not_mem_nil] at atEvent
    all_goals subst access
    · exact write 0 (by decide) p (by simpa [resultRegion] using hit)
    · exact write 8 (by decide) p hit
    · exact write 16 (by decide) p hit
    · exact write 24 (by decide) p hit
    · exact link p (by simpa [linkRegion] using hit)

theorem Replay.observed {base : Val} {rights : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (run : Replay decodeChunk instructions base rights s code events out) :
    observe code s = some events := by
  induction run with
  | nil => rfl
  | step _ _ _ data _ _ ih =>
    rw [observe, data, ih]
    rfl

theorem Replay.append {base : Val} {rights : Authority} {s mid out : Cpu} {left right : List Instr}
    {e f : List Event} (head : Replay decodeChunk instructions base rights s left e mid)
    (tail : Replay decodeChunk instructions base rights mid right f out) :
    Replay decodeChunk instructions base rights s (left ++ right) (e ++ f) out := by
  induction head with
  | nil => exact tail
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih tail)

theorem Replay.keeps_platform {base : Val} {rights : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (run : Replay decodeChunk instructions base rights s code events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem replay {base : Val} (c : Invocation base) :
    ∃ events, Replay decodeChunk instructions base c.authority c.cpu (path c.accepted) events
      (execute (path c.accepted) c.cpu) := by
  let accepted := c.accepted
  let s := c.cpu
  let ready := execute prefixCode s
  have linked : poolWords s s.rip = Crypto.Kzg.FrSub.modulusWords := by rw [c.entry]; exact c.modulus
  have decision := decision s c.live linked c.target
  have output : ready.regs.get .rsi = s.regs.get .rsi := decision.kept .rsi (by simp)
  have stack : ready.regs.get .rsp = s.regs.get .rsp := decision.kept .rsp (by simp)
  have entered : s.rip = base + BitVec.ofNat 64 0 := by simpa using c.entry
  obtain ⟨early, first⟩ := fragment_replay prefix_checked entered c.image c.code_grants
    (prefix_grants c) decision.live
  have branch := serial s c.live linked c.target c.returnCanonical c.keeps_link accepted c.accepted_correct
  have stayed : loaded instructions base ready := by
    have memory : ready.mem = s.mem := decision.memory
    simpa only [loaded, memory] using c.image
  have tailGrants := return_grants c ready decision.live output stack accepted
  have live : (execute (if accepted then success else X86_64.failure) ready).ms = none := by
    rw [← execute_append]
    exact branch.live
  have pc : ready.rip = base + if accepted then 84#64 else 105#64 :=
    branch.branchTarget.trans (congrArg (fun p => p + _) c.entry)
  have acceptedRoute (b : Bool) (same : accepted = b) :
      ∃ events, Replay decodeChunk instructions base c.authority ready
        (if accepted then success else X86_64.failure) events
        (execute (if accepted then success else X86_64.failure) ready) := by
    rw [same] at tailGrants live pc ⊢
    cases b
    · exact fragment_replay failure_checked (by simpa using pc) stayed c.code_grants tailGrants live
    · exact fragment_replay success_checked (by simpa using pc) stayed c.code_grants tailGrants live
  obtain ⟨late, last⟩ := acceptedRoute accepted rfl
  refine ⟨early ++ late, ?_⟩
  rw [path, execute_append]
  exact Replay.append first last

end Crypto.BlsSecretKey.X86_64
