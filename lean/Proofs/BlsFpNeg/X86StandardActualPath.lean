import Proofs.X25519Add.X86Rules
import Proofs.BlsFpNeg.X86StandardActualReplay
import Proofs.BlsFpNeg.X86StandardActualRules
import Proofs.X86_64.PlatformFrame

namespace Crypto.BlsFpNeg.X86_64.Standard.ActualRules

open X86 Crypto.Baseline Crypto.BlsFpNeg Crypto.BlsFpNeg.X86_64.Standard
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X25519.Add.X86_64 (loads stores read_loads)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.Keccak256 (byteLength)

def imageInstructions := Crypto.BlsFpNeg.StandardImage.x86Instructions
def tailBody := body ++ [zeroStatus]

def resultAddr (s : Cpu) := s.regs.get .rdi
def inputAddr (s : Cpu) := s.regs.get .rsi
def stackAddr (s : Cpu) := s.regs.get .rsp

structure Grants (base : Val) (authority : Authority) (s : Cpu) : Prop where
  code : ∀ j < byteLength imageInstructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readInput : ∀ j < 48, canonical (inputAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (inputAddr s + BitVec.ofNat 64 j)
  constants : ∀ j < 48, canonical ((base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
    authority.readable ((base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j)
  writes : ∀ j < 48, canonical (resultAddr s + BitVec.ofNat 64 j) = true ∧
    authority.writable (resultAddr s + BitVec.ofNat 64 j)
  readLink : ∀ j < 8, canonical (stackAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (stackAddr s + BitVec.ofNat 64 j)

private theorem range_granted (authority : Authority) (write : Bool) (start : Val) (off : Nat)
    (fit : off + 8 ≤ 48)
    (allowed : ∀ j < 48, canonical (start + BitVec.ofNat 64 j) = true ∧
      (if write then authority.writable else authority.readable) (start + BitVec.ofNat 64 j)) :
    ∀ p, DataByte ⟨write, start + BitVec.ofNat 64 off, 8⟩ p →
      canonical p = true ∧ (if write then authority.writable else authority.readable) p := by
  rintro _ ⟨j, hj, rfl⟩
  change j < 8 at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allowed _ (by omega)

private theorem permitted {base : Val} {s : Cpu} {authority : Authority}
    (entry : Grants base authority s) (i : Instr) (site : Site)
    {off : Nat} (atSite : (off, i, site) ∈ siteTable)
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ byteLength imageInstructions) :
    ∃ data, localAccesses s i = some data ∧ PermittedAccesses authority s i data := by
  have fetchOK : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ authority.executable p := by
    rintro p ⟨j, hj, rfl⟩
    change j < i.len at hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.code _ (by omega)
  obtain ⟨access, within⟩ := site_sound off i site s base atSite pc
  refine ⟨siteAccess base s site, access, fetchOK, ?_⟩
  intro a ha p hp
  cases site with
  | plain => simp [siteAccess] at ha
  | link =>
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨j, hj, rfl⟩ := hp
    exact entry.readLink j hj
  | readInput offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (inputAddr s) offset within entry.readInput _ hp
  | readConstant offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) offset within entry.constants _ hp
  | store offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority true (resultAddr s) offset within entry.writes _ hp

def checkPath : Nat → List (Instr × Site) → Bool
  | _, [] => true
  | off, (i, site) :: tail =>
    decide (decodeAt imageInstructions off = some i ∧ off + i.len ≤ byteLength imageInstructions ∧
      off < 2 ^ 64) &&
      siteTable.any (fun row => decide (row.1 = off) && decide (row.2.1 = i) && decide (row.2.2 = site)) &&
      (tail.isEmpty || (Crypto.X86_64.linear i && decide (i.op ≠ .ret))) && checkPath (off + i.len) tail

def sites := siteTable.map Prod.snd

theorem sites_actualProgram : sites.map Prod.fst = actualProgram := rfl

set_option maxRecDepth 8192 in
theorem path_checked : checkPath 9 sites = true := by decide +kernel

private theorem actualProgram_snip : actualProgram = tailBody ++ [returnInstr] := by
  simp [tailBody, actualProgram, List.append_assoc]

private theorem body_member (i : Instr) (member : i ∈ actualProgram) (ordinary : i.op ≠ .ret) : i ∈ tailBody := by
  rw [actualProgram_snip] at member
  rcases List.mem_append.mp member with hit | last
  · exact hit
  · exact (ordinary (congrArg Instr.op (List.mem_singleton.mp last))).elim

set_option maxRecDepth 8192 in
private theorem tail_context (i : Instr) (member : i ∈ tailBody) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [tailBody, List.mem_append, List.mem_singleton] at member
  rcases member with h | rfl
  · exact body_context i h s live
  · refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    · intro r kept
      simp only [keeps, zeroStatus, decide_eq_true_eq] at kept
      simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne, kept]

private theorem tail_keeps_unclobbered (i : Instr) (member : i ∈ tailBody) (r : GPR)
    (kept : r ∉ clobbers) : keeps i r = true := by
  have all : ∀ r : GPR, r ∉ clobbers → tailBody.all (fun op => keeps op r) = true := by
    intro reg keep
    cases reg <;> simp [clobbers] at keep <;> decide +kernel
  exact List.all_eq_true.mp (all r kept) i member

set_option maxRecDepth 16384 in
private theorem fragment {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {ops : List (Instr × Site)}
    (checked : checkPath off ops = true) (within : ∀ pair ∈ ops, pair.1 ∈ actualProgram)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded imageInstructions base s)
    (live : s.ms = none) (entry : Grants base authority s)
    (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay imageInstructions base authority s (ops.map Prod.fst) events (execute (ops.map Prod.fst) s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil s⟩
  | cons pair tail ih =>
    obtain ⟨i, site⟩ := pair
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, span, bound⟩, seen⟩, linear⟩, next⟩ := checked
    obtain ⟨⟨addr, op, slot⟩, memberSite, hit⟩ := List.any_eq_true.mp seen
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨eqOff, eqOp⟩, eqSite⟩ := hit
    subst addr
    subst op
    subst slot
    have member := within (i, site) (by simp)
    have checkedForms : actualProgram.all Crypto.BlsFpNeg.X86_64.supported = true := by decide +kernel
    have form := Crypto.BlsFpNeg.X86_64.local_form_of (List.all_eq_true.mp checkedForms i member)
    obtain ⟨data, observed, rights⟩ := permitted entry i site memberSite pc span
    have fetched := fetch_loaded image pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step live fetched form observed rights (.nil _)⟩
    | cons head tail =>
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
      obtain ⟨running, regs⟩ := tail_context i (body_member i member ordinary.2) s live
      have nextPC := form.next_pc live running ordinary.1
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have keep := tail_keeps_unclobbered i (body_member i member ordinary.2)
      have nextEntry : Grants base authority (step i s) := by
        refine ⟨entry.code, ?_, entry.constants, ?_, ?_⟩
        · simpa only [inputAddr, regs .rsi (keep _ (by decide))] using entry.readInput
        · simpa only [resultAddr, regs .rdi (keep _ (by decide))] using entry.writes
        · simpa only [stackAddr, regs .rsp (keep _ (by decide))] using entry.readLink
      have nextImage : loaded imageInstructions base (step i s) := by
        obtain ⟨effect, touched, memory, _⟩ := Crypto.BlsFpNeg.X86_64.local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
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

set_option maxRecDepth 8192 in
theorem path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 9#64) (image : loaded imageInstructions base s) (live : s.ms = none)
    (entry : Grants base authority s) (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay imageInstructions base authority s actualProgram events (execute actualProgram s) := by
  rw [← sites_actualProgram]
  exact fragment path_checked (fun pair seen => by rw [← sites_actualProgram]; exact List.mem_map_of_mem seen)
    (by simpa using pc) image live entry wx

structure SameAddress (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  source : inputAddr s = inputAddr t
  result : resultAddr s = resultAddr t
  stack : stackAddr s = stackAddr t

private theorem accesses_public {off : Nat} {i : Instr} {site : Site} {s t : Cpu} {base : Val}
    (same : SameAddress s t) (present : (off, i, site) ∈ siteTable)
    (pc : s.rip = base + BitVec.ofNat 64 off) : localAccesses s i = localAccesses t i := by
  rw [(site_sound off i site s base present pc).1,
    (site_sound off i site t base present (same.pc.symm.trans pc)).1]
  have src := same.source
  have dst := same.result
  have sp := same.stack
  unfold inputAddr at src
  unfold resultAddr at dst
  unfold stackAddr at sp
  cases site <;> simp [siteAccess, src, dst, sp]

set_option maxRecDepth 16384 in
private theorem trace_fragment {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {ops : List (Instr × Site)} {left right : List Event}
    (one : Replay imageInstructions base a s (ops.map Prod.fst) left outS)
    (other : Replay imageInstructions base b t (ops.map Prod.fst) right outT)
    (same : SameAddress s t)
    {off : Nat} (checked : checkPath off ops = true) (within : ∀ pair ∈ ops, pair.1 ∈ actualProgram)
    (pc : s.rip = base + BitVec.ofNat 64 off) : left = right := by
  induction ops generalizing s t outS outT left right off with
  | nil => cases one; cases other; rfl
  | cons pair tail ih =>
    obtain ⟨i, site⟩ := pair
    cases one with
    | @step _ _ _ _ traceS dataS liveS _ form observedS _ restS =>
      cases other with
      | @step _ _ _ _ traceT dataT liveT _ _ observedT _ restT =>
        simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨_, seen⟩, linear⟩, next⟩ := checked
        obtain ⟨⟨addr, op, slot⟩, memberSite, hit⟩ := List.any_eq_true.mp seen
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
        obtain ⟨⟨eqOff, eqOp⟩, eqSite⟩ := hit
        subst addr
        subst op
        subst slot
        have data := Option.some.inj
          (observedS.symm.trans ((accesses_public same memberSite pc).trans observedT))
        rw [data, same.pc]
        cases tail with
        | nil => cases restS; cases restT; rfl
        | cons head tail =>
          have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
          have inBody := body_member i (within (i, site) (by simp)) ordinary.2
          obtain ⟨afterS, preservedS⟩ := tail_context i inBody s liveS
          obtain ⟨afterT, preservedT⟩ := tail_context i inBody t liveT
          have nextPC := form.next_pc liveS afterS ordinary.1
          have pcAgree : (step i s).rip = (step i t).rip := by
            rw [nextPC, form.next_pc liveT afterT ordinary.1, same.pc]
          rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
          have kept (r : GPR) (keep : r ∉ clobbers) (eq : s.regs.get r = t.regs.get r) :
              (step i s).regs.get r = (step i t).regs.get r :=
            (preservedS r (tail_keeps_unclobbered i inBody r keep)).trans
              (eq.trans (preservedT r (tail_keeps_unclobbered i inBody r keep)).symm)
          have after : SameAddress (step i s) (step i t) :=
            ⟨pcAgree, kept _ (by decide) same.source, kept _ (by decide) same.result,
              kept _ (by decide) same.stack⟩
          rw [ih restS restT after next (fun pair hit => within pair (List.mem_cons_of_mem _ hit)) nextPC]

theorem public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay imageInstructions base a s actualProgram left outS)
    (other : Replay imageInstructions base b t actualProgram right outT)
    (same : SameAddress s t) (pc : s.rip = base + 9#64) : left = right := by
  rw [← sites_actualProgram] at one other
  exact trace_fragment one other same path_checked
    (fun pair hit => by rw [← sites_actualProgram]; exact List.mem_map_of_mem hit)
    (by simpa using pc)

theorem Replay.keeps_platform {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (proof : Replay imageInstructions base authority s ops events t) :
    platformState t = platformState s := by
  induction proof with
  | nil => rfl
  | @step s _ _ _ _ _ live _ form _ _ _ ih =>
    exact ih.trans (form.platform s live)

end Crypto.BlsFpNeg.X86_64.Standard.ActualRules
