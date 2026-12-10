import Proofs.X25519Add.X86Rules
import Proofs.Ed25519Freeze.X86ReplayCore
import Proofs.Ed25519Freeze.X86Rules
import Proofs.X86_64.PlatformFrame

namespace Crypto.Ed25519.Freeze.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X25519.Add.X86_64 (loads stores read_loads)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.Keccak256 (byteLength)

def resultAddr (s : Cpu) := s.regs.get .rsi
def inputAddr (s : Cpu) := s.regs.get .rdi
def stackAddr (s : Cpu) := s.regs.get .rsp

structure Grants (base : Val) (authority : Authority) (s : Cpu) (inputLive : Bool) : Prop where
  code : ∀ j < byteLength x86Instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readInput : inputLive = true → ∀ j < 32, canonical (inputAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (inputAddr s + BitVec.ofNat 64 j)
  writes : ∀ j < 32, canonical (resultAddr s + BitVec.ofNat 64 j) = true ∧
    authority.writable (resultAddr s + BitVec.ofNat 64 j)
  readLink : ∀ j < 8, canonical (stackAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (stackAddr s + BitVec.ofNat 64 j)

private theorem site_exists (i : Instr) (member : i ∈ program) :
    ∃ site : Site, (i, site) ∈ siteTable := by
  have hit : i ∈ siteTable.map Prod.fst := by rw [siteTable_ops]; exact member
  obtain ⟨⟨ii, site⟩, seen, eq⟩ := List.mem_map.mp hit
  change ii = i at eq
  subst i
  exact ⟨site, seen⟩

private theorem range_granted (authority : Authority) (write : Bool) (start : Val) (off : Nat)
    (fit : off + 8 ≤ 32)
    (allowed : ∀ j < 32, canonical (start + BitVec.ofNat 64 j) = true ∧
      (if write then authority.writable else authority.readable) (start + BitVec.ofNat 64 j)) :
    ∀ p, DataByte ⟨write, start + BitVec.ofNat 64 off, 8⟩ p →
      canonical p = true ∧ (if write then authority.writable else authority.readable) p := by
  rintro _ ⟨j, hj, rfl⟩
  change j < 8 at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allowed _ (by omega)

private theorem permitted {base : Val} {s : Cpu} {authority : Authority} {inputLive : Bool}
    (entry : Grants base authority s inputLive) (i : Instr) (member : i ∈ program)
    (input : readsInput i = true → inputLive = true)
    {off : Nat} (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ byteLength x86Instructions) :
    ∃ data, localAccesses s i = some data ∧ PermittedAccesses authority s i data := by
  have fetchOK : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ authority.executable p := by
    rintro p ⟨j, hj, rfl⟩
    change j < i.len at hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.code _ (by omega)
  obtain ⟨site, atSite⟩ := site_exists i member
  obtain ⟨access, within⟩ := site_sound i site s atSite
  refine ⟨siteAccess s site, access, fetchOK, ?_⟩
  intro a ha p hp
  cases site with
  | plain => simp [siteAccess] at ha
  | link =>
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨j, hj, rfl⟩ := hp
    exact entry.readLink j hj
  | readLeft offset =>
    obtain rfl := List.mem_singleton.mp ha
    have live := input (site_input i offset atSite)
    exact range_granted authority false (inputAddr s) offset within.1 (entry.readInput live) _ hp
  | store offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority true (resultAddr s) offset within entry.writes _ hp

def checkPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt x86Instructions off = some i ∧ off + i.len ≤ byteLength x86Instructions ∧ off < 2 ^ 64) &&
      (tail.isEmpty || (Crypto.X86_64.linear i && decide (i.op ≠ .ret))) && checkPath (off + i.len) tail

set_option maxRecDepth 8192 in
theorem path_checked : checkPath 0 program = true := by decide +kernel

private theorem program_snip : program = body ++ [returnInstr] := by
  simp [body, program, List.append_assoc]

private theorem body_member (i : Instr) (member : i ∈ program) (ordinary : i.op ≠ .ret) : i ∈ body := by
  rw [program_snip] at member
  rcases List.mem_append.mp member with hit | last
  · exact hit
  · exact (ordinary (congrArg Instr.op (List.mem_singleton.mp last))).elim

set_option maxRecDepth 16384 in
private theorem fragment {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    {inputLive : Bool}
    (checked : checkPath off ops = true) (within : ∀ i ∈ ops, i ∈ program)
    (input : ∀ i ∈ ops, readsInput i = true → inputLive = true)
    (inputStable : ∀ i ∈ ops, inputLive = true → keeps i .rdi = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded x86Instructions base s)
    (live : s.ms = none) (entry : Grants base authority s inputLive)
    (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay x86Instructions base authority s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons i tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, span, bound⟩, linear⟩, next⟩ := checked
    have member := within i (by simp)
    have form := local_form i member
    obtain ⟨data, observed, rights⟩ := permitted entry i member (input i (by simp)) pc span
    have fetched := fetch_loaded image pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step live fetched form observed rights (.nil _)⟩
    | cons head tail =>
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
      obtain ⟨running, regs⟩ := body_context i (body_member i member ordinary.2) s live
      have nextPC := form.next_pc live running ordinary.1
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have nextEntry : Grants base authority (step i s) inputLive := by
        refine ⟨entry.code, ?_, ?_, ?_⟩
        · intro indicated
          simpa only [inputAddr, regs .rdi (inputStable i (by simp) indicated)] using entry.readInput indicated
        · simpa only [resultAddr, regs .rsi (keeps_unclobbered i (body_member i member ordinary.2) _ (by decide))] using entry.writes
        · simpa only [stackAddr, regs .rsp (keeps_unclobbered i (body_member i member ordinary.2) _ (by decide))] using entry.readLink
      have nextImage : loaded x86Instructions base (step i s) := by
        obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
        intro j inside
        let addr := base + BitVec.ofNat 64 j
        have noStore : ¬effect.touches addr := by
          intro hit
          obtain ⟨access, has, writes, atByte⟩ := touched _ hit
          have can := (rights.2 access has addr atByte).2
          exact wx addr (entry.code j inside).2 (by simpa [writes] using can)
        change UInt8.ofBitVec ((step i s).mem.read addr) = _
        rw [memory, effect.frame _ _ noStore]
        exact image j inside
      obtain ⟨events, after⟩ := ih next (fun j hit => within j (List.mem_cons_of_mem _ hit))
        (fun j hit => input j (List.mem_cons_of_mem _ hit))
        (fun j hit => inputStable j (List.mem_cons_of_mem _ hit))
        nextPC nextImage running nextEntry
      exact ⟨_, .step live fetched form observed rights after⟩

def tailCode : List Instr := fold ++ fold ++ addOffset ++ select ++ stores ++ [zeroStatus, returnInstr]

private theorem program_phases : program = loads ++ tailCode := by
  simp [program, tailCode, List.append_assoc]

private theorem load_member (i : Instr) (h : i ∈ loads) : i ∈ program := by
  rw [program_phases]
  exact List.mem_append.mpr (Or.inl h)

private theorem tail_member (i : Instr) (h : i ∈ tailCode) : i ∈ program := by
  rw [program_phases]
  exact List.mem_append.mpr (Or.inr h)

private theorem loads_keep_input (i : Instr) (h : i ∈ loads) : keeps i .rdi = true := by
  have valid : loads.all (fun i => keeps i .rdi) = true := by decide +kernel
  exact List.all_eq_true.mp valid i h

private theorem tail_no_input (i : Instr) (h : i ∈ tailCode) : readsInput i = false := by
  have valid : tailCode.all (fun i => !readsInput i) = true := by decide +kernel
  have disallowed := List.all_eq_true.mp valid i h
  cases test : readsInput i <;> simp_all

private theorem loads_checked : checkPath 0 loads = true := by decide +kernel
private theorem tail_checked : checkPath 15 tailCode = true := by decide +kernel

private theorem loads_stack (s : Cpu) (live : s.ms = none) :
    stackAddr (execute loads s) = stackAddr s := by
  simp (config := {decide := true}) [stackAddr, execute, loads, load_word_effect, live,
    Regs.get_set_ne]

private theorem append_run {base : Val} {auth : Authority} {s middle out : Cpu}
    {left right : List Instr} {eventsL eventsR : List Event}
    (front : Replay x86Instructions base auth s left eventsL middle)
    (back : Replay x86Instructions base auth middle right eventsR out) :
    Replay x86Instructions base auth s (left ++ right) (eventsL ++ eventsR) out := by
  induction front with
  | nil => exact back
  | step live fetch form obs grants _ ih => exact .step live fetch form obs grants (ih back)

structure Path {base : Val} {authority : Authority} (s : Cpu) (a b : List Event) : Prop where
  loaded : Replay x86Instructions base authority s loads a (execute loads s)
  finished : Replay x86Instructions base authority (execute loads s) tailCode b (execute program s)

set_option maxRecDepth 8192 in
theorem Path.full {base : Val} {authority : Authority} {s : Cpu} {a b : List Event}
    (p : Path (base := base) (authority := authority) s a b) :
    Replay x86Instructions base authority s program (a ++ b) (execute program s) := by
  rw [program_phases]
  exact append_run p.loaded p.finished

set_option maxRecDepth 8192 in
theorem path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded x86Instructions base s) (live : s.ms = none)
    (entry : Grants base authority s true) (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ a b, Path (base := base) (authority := authority) s a b := by
  obtain ⟨a, first⟩ := fragment loads_checked load_member (fun _ _ _ => rfl)
    (fun i mem _ => loads_keep_input i mem) (by simpa using pc) image live entry wx
  let middle := execute loads s
  obtain ⟨_, _, dest, mem, running, rip⟩ := read_loads s live
  change middle.regs.get .rsi = s.regs.get .rsi at dest
  change middle.mem = s.mem at mem
  change middle.rip = s.rip + 15 at rip
  have stack : stackAddr middle = stackAddr s := loads_stack s live
  have nextImage : loaded x86Instructions base middle := by
    intro j hj
    change UInt8.ofBitVec (middle.mem.read _) = _
    rw [mem]
    exact image j hj
  have tailEntry : Grants base authority middle false :=
    ⟨entry.code, fun h => by contradiction, by simpa only [resultAddr, dest] using entry.writes,
      by simpa only [stack] using entry.readLink⟩
  obtain ⟨b, last⟩ := fragment tail_checked tail_member
    (fun i has read => by rw [tail_no_input i has] at read; contradiction)
    (fun _ _ h => by contradiction) (by rw [rip, pc]; rfl) nextImage running tailEntry wx
  refine ⟨a, b, first, ?_⟩
  have execution : execute program s = execute tailCode middle := by
    simp only [program_phases, middle, execute, List.foldl_append]
  rw [execution]
  exact last

structure SameAddress (s t : Cpu) (inputLive : Bool := true) : Prop where
  pc : s.rip = t.rip
  source : inputLive = true → inputAddr s = inputAddr t
  result : resultAddr s = resultAddr t
  stack : stackAddr s = stackAddr t

private theorem accesses_public (i : Instr) {s t : Cpu} {inputLive : Bool}
    (same : SameAddress s t inputLive) (member : i ∈ program)
    (enabled : readsInput i = true → inputLive = true) : localAccesses s i = localAccesses t i := by
  obtain ⟨site, present⟩ := site_exists i member
  rw [(site_sound i site s present).1, (site_sound i site t present).1]
  cases site with
  | readLeft off =>
    have h := same.source (enabled (site_input i off present))
    change s.regs.get .rdi = t.regs.get .rdi at h
    simp [siteAccess, h]
  | plain => rfl
  | store off =>
    have h := same.result
    change s.regs.get .rsi = t.regs.get .rsi at h
    simp [siteAccess, h]
  | link =>
    have h := same.stack
    change s.regs.get .rsp = t.regs.get .rsp at h
    simp [siteAccess, h]

set_option maxRecDepth 16384 in
private theorem trace_fragment {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {ops : List Instr} {left right : List Event} (one : Replay x86Instructions base a s ops left outS)
    (other : Replay x86Instructions base b t ops right outT) {inputLive : Bool}
    (same : SameAddress s t inputLive)
    {off : Nat} (checked : checkPath off ops = true) (within : ∀ i ∈ ops, i ∈ program)
    (input : ∀ i ∈ ops, readsInput i = true → inputLive = true)
    (inputStable : ∀ i ∈ ops, inputLive = true → keeps i .rdi = true) : left = right := by
  induction one generalizing t outT right off with
  | nil => cases other; rfl
  | @step s outS i tail traceS dataS liveS _ form observedS _ restS ih =>
    cases other with
    | @step _ _ _ _ traceT dataT liveT _ _ observedT _ restT =>
      have member := within i (by simp)
      have data := Option.some.inj (observedS.symm.trans ((accesses_public i same member (input i (by simp))).trans observedT))
      rw [data, same.pc]
      cases tail with
      | nil => cases restS; cases restT; rfl
      | cons next tail =>
        simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
        have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using checked.1.2
        have body := body_member i member ordinary.2
        obtain ⟨afterS, preservedS⟩ := body_context i body s liveS
        obtain ⟨afterT, preservedT⟩ := body_context i body t liveT
        have nextPC : (step i s).rip = (step i t).rip := by
          rw [form.next_pc liveS afterS ordinary.1, form.next_pc liveT afterT ordinary.1, same.pc]
        have kept (r : GPR) (keep : keeps i r = true) (eq : s.regs.get r = t.regs.get r) :
            (step i s).regs.get r = (step i t).regs.get r :=
          (preservedS r keep).trans (eq.trans (preservedT r keep).symm)
        have after : SameAddress (step i s) (step i t) inputLive :=
          ⟨nextPC, fun h => kept _ (inputStable i (by simp) h) (same.source h),
            kept _ (keeps_unclobbered i body _ (by decide)) same.result,
            kept _ (keeps_unclobbered i body _ (by decide)) same.stack⟩
        have remaining : checkPath (off + i.len) (next :: tail) = true := by
          simpa only [checkPath, Bool.and_eq_true, decide_eq_true_eq] using checked.2
        rw [ih restT after remaining (fun j hit => within j (List.mem_cons_of_mem _ hit))
          (fun j hit => input j (List.mem_cons_of_mem _ hit))
          (fun j hit => inputStable j (List.mem_cons_of_mem _ hit))]

theorem public_trace {base : Val} {authA authB : Authority} {s t : Cpu} {a b c d : List Event}
    (one : Path (base := base) (authority := authA) s a b)
    (other : Path (base := base) (authority := authB) t c d)
    (liveS : s.ms = none) (liveT : t.ms = none) (same : SameAddress s t) : a ++ b = c ++ d := by
  have first := trace_fragment one.loaded other.loaded same loads_checked load_member
    (fun _ _ _ => rfl) (fun i h _ => loads_keep_input i h)
  obtain ⟨_, _, destS, _, _, ripS⟩ := read_loads s liveS
  obtain ⟨_, _, destT, _, _, ripT⟩ := read_loads t liveT
  have next : SameAddress (execute loads s) (execute loads t) false := by
    refine ⟨?_, fun h => by contradiction, ?_, ?_⟩
    · rw [ripS, ripT, same.pc]
    · exact destS.trans (same.result.trans destT.symm)
    · exact (loads_stack s liveS).trans (same.stack.trans (loads_stack t liveT).symm)
  have second := trace_fragment one.finished other.finished next tail_checked tail_member
    (fun i h read => by rw [tail_no_input i h] at read; contradiction) (fun _ _ h => by contradiction)
  rw [first, second]

theorem Replay.keeps_platform {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (proof : Replay x86Instructions base authority s ops events t)
    (within : ∀ i ∈ ops, i ∈ program) : platformState t = platformState s := by
  induction proof with
  | nil => rfl
  | @step s _ i tail events data live _ form _ _ _ ih =>
    exact (ih (fun j hit => within j (List.mem_cons_of_mem _ hit))).trans
      (form.platform s live)

end Crypto.Ed25519.Freeze.X86_64
