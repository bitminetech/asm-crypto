import Proofs.X25519Add.X86ReplayCore
import Proofs.Curve25519Sub.X86Rules
import Proofs.X86_64.PlatformFrame

namespace Crypto.Curve25519Sub.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add.X86_64 (loaded decodeAt fetch_loaded Replay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (LocalForm localAccesses local_memory_effect)
open Crypto.Keccak256 (byteLength)

def resultAddr (s : Cpu) := s.regs.get .rdi
def leftAddr (s : Cpu) := s.regs.get .rsi
def rightAddr (s : Cpu) := s.regs.get .rdx
def stackAddr (s : Cpu) := s.regs.get .rsp

structure Grants (base : Val) (authority : Authority) (s : Cpu) : Prop where
  code : ∀ j < byteLength instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readLeft : ∀ j < 32, canonical (leftAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (leftAddr s + BitVec.ofNat 64 j)
  readRight : ∀ j < 32, canonical (rightAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (rightAddr s + BitVec.ofNat 64 j)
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

private theorem permitted {base : Val} {s : Cpu} {authority : Authority}
    (entry : Grants base authority s) (i : Instr) (member : i ∈ program)
    {off : Nat} (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ byteLength instructions) :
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
    exact range_granted authority false (leftAddr s) offset within entry.readLeft _ hp
  | readRight offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (rightAddr s) offset within entry.readRight _ hp
  | store offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority true (resultAddr s) offset within entry.writes _ hp

def checkPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt instructions off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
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
    (checked : checkPath off ops = true) (within : ∀ i ∈ ops, i ∈ program)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded instructions base s)
    (live : s.ms = none) (entry : Grants base authority s)
    (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay instructions base authority s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons i tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, span, bound⟩, linear⟩, next⟩ := checked
    have member := within i (by simp)
    have form : LocalForm i := .scalar (scalar_local i member)
    obtain ⟨data, observed, rights⟩ := permitted entry i member pc span
    have fetched := fetch_loaded image pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step live fetched form observed rights (.nil _)⟩
    | cons head tail =>
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
      obtain ⟨running, regs⟩ := body_context i (body_member i member ordinary.2) s live
      have nextPC := form.next_pc live running ordinary.1
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have nextEntry : Grants base authority (step i s) := by
        refine ⟨entry.code, ?_, ?_, ?_, ?_⟩
        · simpa only [leftAddr, regs .rsi (by decide)] using entry.readLeft
        · simpa only [rightAddr, regs .rdx (by decide)] using entry.readRight
        · simpa only [resultAddr, regs .rdi (by decide)] using entry.writes
        · simpa only [stackAddr, regs .rsp (by decide)] using entry.readLink
      have nextImage : loaded instructions base (step i s) := by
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
        nextPC nextImage running nextEntry
      exact ⟨_, .step live fetched form observed rights after⟩

theorem path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded instructions base s) (live : s.ms = none)
    (entry : Grants base authority s) (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay instructions base authority s program events (execute program s) :=
  fragment path_checked (fun _ h => h) (by simpa using pc) image live entry wx

structure SameAddress (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  left : leftAddr s = leftAddr t
  right : rightAddr s = rightAddr t
  result : resultAddr s = resultAddr t
  stack : stackAddr s = stackAddr t

private theorem accesses_public (i : Instr) {s t : Cpu} (same : SameAddress s t) (member : i ∈ program) :
    localAccesses s i = localAccesses t i := by
  obtain ⟨site, present⟩ := site_exists i member
  rw [(site_sound i site s present).1, (site_sound i site t present).1]
  have a := same.left
  have b := same.right
  have dest := same.result
  have sp := same.stack
  unfold leftAddr at a
  unfold rightAddr at b
  unfold resultAddr at dest
  unfold stackAddr at sp
  cases site <;> simp [siteAccess, a, b, dest, sp]

set_option maxRecDepth 16384 in
private theorem trace_fragment {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {ops : List Instr} {left right : List Event} (one : Replay instructions base a s ops left outS)
    (other : Replay instructions base b t ops right outT) (same : SameAddress s t)
    {off : Nat} (checked : checkPath off ops = true) (within : ∀ i ∈ ops, i ∈ program) : left = right := by
  induction one generalizing t outT right off with
  | nil => cases other; rfl
  | @step s outS i tail traceS dataS liveS _ form observedS _ restS ih =>
    cases other with
    | @step _ _ _ _ traceT dataT liveT _ _ observedT _ restT =>
      have member := within i (by simp)
      have data := Option.some.inj (observedS.symm.trans ((accesses_public i same member).trans observedT))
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
        have kept (r : GPR) (keep : r ∉ clobbers) (eq : s.regs.get r = t.regs.get r) :
            (step i s).regs.get r = (step i t).regs.get r :=
          (preservedS r keep).trans (eq.trans (preservedT r keep).symm)
        have after : SameAddress (step i s) (step i t) :=
          ⟨nextPC, kept _ (by decide) same.left, kept _ (by decide) same.right,
            kept _ (by decide) same.result, kept _ (by decide) same.stack⟩
        have remaining : checkPath (off + i.len) (next :: tail) = true := by
          simpa only [checkPath, Bool.and_eq_true, decide_eq_true_eq] using checked.2
        rw [ih restT after remaining (fun j hit => within j (List.mem_cons_of_mem _ hit))]

theorem public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay instructions base a s program left outS)
    (other : Replay instructions base b t program right outT) (same : SameAddress s t) : left = right :=
  trace_fragment one other same path_checked (fun _ h => h)

theorem replay_keeps_platform {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (proof : Replay instructions base authority s ops events t)
    (within : ∀ i ∈ ops, i ∈ program) : platformState t = platformState s := by
  induction proof with
  | nil => rfl
  | @step s _ i tail events data _ _ _ _ _ _ ih =>
    exact (ih (fun j hit => within j (List.mem_cons_of_mem _ hit))).trans
      (scalar_platform_frame i s (scalar_local i (within _ (by simp))))

end Crypto.Curve25519Sub.X86_64
