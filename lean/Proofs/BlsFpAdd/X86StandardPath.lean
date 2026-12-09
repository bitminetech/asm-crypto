import Proofs.BlsFpAdd.X86StandardRules
import Proofs.X86_64.PlatformFrame

namespace Crypto.BlsFpAdd.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event platformState scalar_platform_frame)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.P256.ModAdd.X86_64 (dataAccesses local_memory_effect LocalForm loaded decodeAt fetch_loaded
  Replay ScheduledExecution checkFragment operation_checked)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.BlsFpSub.X86_64 (inputs)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.Keccak256 (byteLength)

def x86Instructions := Crypto.BlsFpAdd.StandardImage.x86Instructions
def tailBody := body ++ [zeroStatus]

def resultAddr (s : Cpu) := s.regs.get .rdi
def inputAddr (s : Cpu) := s.regs.get .rsi
def rightAddr (s : Cpu) := s.regs.get .rdx
def stackAddr (s : Cpu) := s.regs.get .rsp

structure Grants (base : Val) (authority : Authority) (off : Nat) (s : Cpu) : Prop where
  code : ∀ j < byteLength x86Instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readInput : off < 61 → ∀ j < 48, canonical (inputAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (inputAddr s + BitVec.ofNat 64 j)
  readRight : off < 61 → ∀ j < 48, canonical (rightAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (rightAddr s + BitVec.ofNat 64 j)
  constants : ∀ j < 48, canonical ((base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
    authority.readable ((base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j)
  writes : ∀ j < 48, canonical (resultAddr s + BitVec.ofNat 64 j) = true ∧
    authority.writable (resultAddr s + BitVec.ofNat 64 j)
  readSaved : ∀ j < 48, canonical (resultAddr s + BitVec.ofNat 64 j) = true ∧
    authority.readable (resultAddr s + BitVec.ofNat 64 j)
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
    {off : Nat} (entry : Grants base authority off s) (i : Instr) (site : Site)
    (atSite : (off, i, site) ∈ siteTable)
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ byteLength x86Instructions) :
    ∃ data, dataAccesses s i = some data ∧ PermittedAccesses authority s i data := by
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
  | left offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (inputAddr s) offset within.2 (entry.readInput within.1) _ hp
  | right offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (rightAddr s) offset within.2 (entry.readRight within.1) _ hp
  | pool offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) offset within entry.constants _ hp
  | saved offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority false (resultAddr s) offset within entry.readSaved _ hp
  | store offset =>
    obtain rfl := List.mem_singleton.mp ha
    exact range_granted authority true (resultAddr s) offset within entry.writes _ hp

def checkPath : Nat → List (Instr × Site) → Bool
  | _, [] => true
  | off, (i, site) :: tail =>
    decide (decodeAt x86Instructions off = some i ∧ off + i.len ≤ byteLength x86Instructions ∧
      off < 2 ^ 64) &&
      siteTable.any (fun row => decide (row.1 = off) && decide (row.2.1 = i) && decide (row.2.2 = site)) &&
      (tail.isEmpty || (Crypto.X86_64.linear i && decide (i.op ≠ .ret))) && checkPath (off + i.len) tail

def sites := siteTable.map Prod.snd

theorem sites_program : sites.map Prod.fst = program := rfl

set_option maxRecDepth 8192 in
theorem path_checked : checkPath 12 sites = true := by decide +kernel

private theorem program_snip : program = tailBody ++ [returnInstr] := by
  simp [tailBody, body, program, code, List.append_assoc]

private theorem body_member (i : Instr) (member : i ∈ program) (ordinary : i.op ≠ .ret) : i ∈ tailBody := by
  rw [program_snip] at member
  rcases List.mem_append.mp member with hit | last
  · exact hit
  · exact (ordinary (congrArg Instr.op (List.mem_singleton.mp last))).elim

set_option maxRecDepth 8192 in
private theorem early_kept {off : Nat} {i : Instr} {site : Site}
    (found : (off, i, site) ∈ siteTable) (early : off + i.len < 61) :
    keeps i .rsi = true ∧ keeps i .rdx = true := by
  have all : siteTable.all (fun row => if row.1 + row.2.1.len < 61
      then keeps row.2.1 .rsi && keeps row.2.1 .rdx else true) = true := by decide +kernel
  have checked := List.all_eq_true.mp all (off, i, site) found
  simpa only [if_pos early, Bool.and_eq_true] using checked

set_option maxRecDepth 8192 in
private theorem tail_context (i : Instr) (mem : i ∈ tailBody) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [tailBody, List.mem_append, List.mem_singleton] at mem
  rcases mem with h | rfl
  · exact body_context i h s live
  · refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    · intro r kept
      simp only [keeps, zeroStatus, decide_eq_true_eq] at kept
      simp (config := {decide := true}) [zeroStatus, step, Cpu.stopped, live,
        Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne, kept]

private theorem kept_by_body (i : Instr) (mem : i ∈ tailBody) :
    keeps i .rdi = true ∧ keeps i .rsp = true := by
  have checked : tailBody.all (fun op => keeps op .rdi && keeps op .rsp) = true := by decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked i mem)

set_option maxRecDepth 16384 in
private theorem fragment {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {ops : List (Instr × Site)}
    (checked : checkPath off ops = true) (within : ∀ pair ∈ ops, pair.1 ∈ program)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded x86Instructions base s)
    (live : s.ms = none) (entry : Grants base authority off s)
    (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay x86Instructions base authority s (ops.map Prod.fst) events (execute (ops.map Prod.fst) s) := by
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
    have supported : program.all (fun op => Crypto.P256.ModAdd.X86_64.operationChecked op.op) = true :=
      by decide +kernel
    have form := operation_checked (List.all_eq_true.mp supported i member)
    obtain ⟨data, observed, rights⟩ := permitted entry i site memberSite pc span
    have fetched := fetch_loaded image pc bound parsed
    cases tail with
    | nil => exact ⟨_, .step live fetched form observed rights (.nil _)⟩
    | cons head tail =>
      have ordinary : Crypto.X86_64.linear i = true ∧ i.op ≠ .ret := by simpa using linear
      obtain ⟨running, regs⟩ := tail_context i (body_member i member ordinary.2) s live
      have nextPC := form.next_pc live running ordinary.1
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have saved := kept_by_body i (body_member i member ordinary.2)
      have nextEntry : Grants base authority (off + i.len) (step i s) := by
        refine ⟨entry.code, ?_, ?_, entry.constants, ?_, ?_, ?_⟩
        · intro early
          simpa only [inputAddr, regs .rsi (early_kept memberSite early).1] using entry.readInput (by omega)
        · intro early
          simpa only [rightAddr, regs .rdx (early_kept memberSite early).2] using entry.readRight (by omega)
        · simpa only [resultAddr, regs .rdi saved.1] using entry.writes
        · simpa only [resultAddr, regs .rdi saved.1] using entry.readSaved
        · simpa only [stackAddr, regs .rsp saved.2] using entry.readLink
      have nextImage : loaded x86Instructions base (step i s) := by
        obtain ⟨effect, touched, memory, _⟩ := local_memory_effect s s.mem i data form live observed (fun _ _ => rfl)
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
    (pc : s.rip = base + 12#64) (image : loaded x86Instructions base s) (live : s.ms = none)
    (entry : Grants base authority 12 s) (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay x86Instructions base authority s program events (execute program s) := by
  rw [← sites_program]
  exact fragment path_checked (fun pair seen => by rw [← sites_program]; exact List.mem_map_of_mem seen)
    (by simpa using pc) image live entry wx

structure SameAddress (s t : Cpu) (off : Nat) : Prop where
  pc : s.rip = t.rip
  source : off < 61 → inputAddr s = inputAddr t ∧ rightAddr s = rightAddr t
  result : resultAddr s = resultAddr t
  stack : stackAddr s = stackAddr t

private theorem accesses_public {off : Nat} {i : Instr} {site : Site} {s t : Cpu} {base : Val}
    (same : SameAddress s t off) (present : (off, i, site) ∈ siteTable)
    (pc : s.rip = base + BitVec.ofNat 64 off) : dataAccesses s i = dataAccesses t i := by
  obtain ⟨siteS, span⟩ := site_sound off i site s base present pc
  have siteT := (site_sound off i site t base present (same.pc.symm.trans pc)).1
  rw [siteS, siteT]
  have dst := same.result
  have sp := same.stack
  unfold resultAddr at dst
  unfold stackAddr at sp
  cases site with
  | left j =>
    have agree : s.regs.get .rsi = t.regs.get .rsi := (same.source span.1).1
    simp [siteAccess, agree]
  | right j =>
    have agree : s.regs.get .rdx = t.regs.get .rdx := (same.source span.1).2
    simp [siteAccess, agree]
  | plain | pool | saved | store | link => simp [siteAccess, dst, sp]

set_option maxRecDepth 16384 in
private theorem trace_fragment {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {ops : List (Instr × Site)} {left right : List Event}
    (one : Replay x86Instructions base a s (ops.map Prod.fst) left outS)
    (other : Replay x86Instructions base b t (ops.map Prod.fst) right outT)
    {off : Nat} (same : SameAddress s t off) (checked : checkPath off ops = true) (within : ∀ pair ∈ ops, pair.1 ∈ program)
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
          have kept (r : GPR) (keep : keeps i r = true) (eq : s.regs.get r = t.regs.get r) :
              (step i s).regs.get r = (step i t).regs.get r :=
            (preservedS r keep).trans (eq.trans (preservedT r keep).symm)
          have writes := kept_by_body i inBody
          have after : SameAddress (step i s) (step i t) (off + i.len) := by
            refine ⟨pcAgree, ?_, kept _ writes.1 same.result, kept _ writes.2 same.stack⟩
            intro early
            have paths := early_kept memberSite early
            have current := same.source (by omega)
            exact ⟨kept _ paths.1 current.1, kept _ paths.2 current.2⟩
          rw [ih restS restT after next (fun pair hit => within pair (List.mem_cons_of_mem _ hit)) nextPC]

theorem public_trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {left right : List Event}
    (one : Replay x86Instructions base a s program left outS)
    (other : Replay x86Instructions base b t program right outT)
    (same : SameAddress s t 12) (pc : s.rip = base + 12#64) : left = right := by
  rw [← sites_program] at one other
  exact trace_fragment one other same path_checked
    (fun pair hit => by rw [← sites_program]; exact List.mem_map_of_mem hit)
    (by simpa using pc)

private theorem form_platform {i : Instr} (form : LocalForm i) (s : Cpu) (live : s.ms = none) :
    platformState (X86.step i s) = platformState s := by
  cases form with
  | scalar attached => exact scalar_platform_frame i s attached
  | selectRegister condition dst source width shape =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, platformState]
  | select condition dst source width unlocked shape =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip, platformState]

theorem Replay.keeps_platform {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (proof : Replay x86Instructions base authority s ops events t) :
    platformState t = platformState s := by
  induction proof with
  | nil => rfl
  | @step s _ _ _ _ _ live _ form _ _ _ ih =>
    exact ih.trans (form_platform form s live)

end Crypto.BlsFpAdd.X86_64.Standard
