import Proofs.X25519.X86PrologueReplay
import Proofs.X25519.X86PointEntry
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte dataAccesses operandAccess linear)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64
  (loadWord saveWord readWord writeWord storeImmediate store_immediate_effect
    load_word_accesses save_word_accesses operation_checked localAccesses)
open Crypto.Ed25519.Freeze.X86_64 (btr63)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

def inputCode : List Instr := loadScalar ++ loadCoordinate ++ initializePoints

def InputAddresses (s t : Cpu) : Prop :=
  t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rdi = s.regs.get .rdi ∧ t.regs.get .rsi = s.regs.get .rsi

theorem InputAddresses.trans {a b c : Cpu} (early : InputAddresses a b) (late : InputAddresses b c) :
    InputAddresses a c :=
  ⟨late.1.trans early.1, late.2.1.trans early.2.1, late.2.2.trans early.2.2⟩

private theorem regs_hold {s t : Cpu} {r : GPR} {v : Val} (registers : t.regs = s.regs.set r v)
    (different : r ≠ .rsp ∧ r ≠ .rdi ∧ r ≠ .rsi) : InputAddresses s t := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [registers, Regs.get_set_ne _ _ _ _ (by first | exact different.1 | exact different.2.1 | exact different.2.2)]

inductive SetupOp : Instr → Prop where
  | readScalar (offset : Nat) (fit : offset + 8 ≤ 32) (len : Nat) :
    SetupOp (loadWord .rax .rdi (BitVec.ofNat 64 offset) len)
  | readCoordinate (offset : Nat) (fit : offset + 8 ≤ 32) (len : Nat) :
    SetupOp (loadWord .rax .rsi (BitVec.ofNat 64 offset) len)
  | storeWord (offset : Nat) (fit : offset + 8 ≤ 512) (len : Nat) :
    SetupOp (saveWord .rsp (BitVec.ofNat 64 offset) .rax len)
  | storeOne (offset : Nat) (fit : offset + 8 ≤ 512) (len : Nat) :
    SetupOp (initOne (BitVec.ofNat 64 offset) len)
  | dest : SetupOp saveDestination
  | clampBottom : SetupOp clampLow
  | clampTop : SetupOp setHigh
  | clearHigh : SetupOp (btr63 .rax)
  | clearWord : SetupOp ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | clearPrevious : SetupOp ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
  | counter : SetupOp ⟨.mov .d (.reg .r12) (.imm 254), 6⟩

private def footprints (s : Cpu) (event : DataAccess) : Prop :=
  (∃ offset : Nat, offset + 8 ≤ 512 ∧
    event = writeWord (s.regs.get .rsp + BitVec.ofNat 64 offset)) ∨
  (∃ offset : Nat, offset + 8 ≤ 32 ∧
    event = readWord (s.regs.get .rdi + BitVec.ofNat 64 offset)) ∨
  (∃ offset : Nat, offset + 8 ≤ 32 ∧
    event = readWord (s.regs.get .rsi + BitVec.ofNat 64 offset))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem SetupOp.effect {i : Instr} (kind : SetupOp i) (s : Cpu) (live : s.ms = none) :
    ∃ data, siteAccesses s i = some data ∧ (∀ e ∈ data, footprints s e) ∧
      InputAddresses s (step i s) ∧ (step i s).ms = none := by
  cases kind with
  | readScalar off fit len =>
    have e := load_qword s .rax .rdi (BitVec.ofNat 64 off) len live
    exact ⟨_, observed_site (load_word_accesses s _ _ _ _),
      fun x hit => .inr (.inl ⟨off, fit, List.mem_singleton.mp hit⟩),
      (by simp (config := {decide := true}) [InputAddresses, e, Regs.get_set_ne]), (congrArg Cpu.ms e).trans live⟩
  | readCoordinate off fit len =>
    have e := load_qword s .rax .rsi (BitVec.ofNat 64 off) len live
    exact ⟨_, observed_site (load_word_accesses s _ _ _ _),
      fun x hit => .inr (.inr ⟨off, fit, List.mem_singleton.mp hit⟩),
      (by simp (config := {decide := true}) [InputAddresses, e, Regs.get_set_ne]), (congrArg Cpu.ms e).trans live⟩
  | storeWord off fit len =>
    have e := store_qword s .rsp (BitVec.ofNat 64 off) .rax len live
    exact ⟨_, observed_site (save_word_accesses s _ _ _ _),
      fun x hit => .inl ⟨off, fit, List.mem_singleton.mp hit⟩,
      by rw [e]; exact ⟨rfl, rfl, rfl⟩, (congrArg Cpu.ms e).trans live⟩
  | storeOne off fit len =>
    have e := store_immediate_effect s .rsp (BitVec.ofNat 64 off) 1 len live
    change step (initOne (BitVec.ofNat 64 off) len) s = _ at e
    have accesses : localAccesses s (initOne (BitVec.ofNat 64 off) len) =
        some [writeWord (s.regs.get .rsp + BitVec.ofNat 64 off)] := by
      simp [initOne, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
        Ea.addr, Ea.offset, writeWord]
    exact ⟨_, observed_site accesses, fun x hit => .inl ⟨off, fit, List.mem_singleton.mp hit⟩,
      by rw [e]; exact ⟨rfl, rfl, rfl⟩, (congrArg Cpu.ms e).trans live⟩
  | clampTop =>
    have effect := clamp_high s live
    exact ⟨[], extra_accesses .clamp s, (fun x empty => False.elim (List.not_mem_nil empty)),
      regs_hold (s := s) (r := .rax) (congrArg Prod.fst effect) (by decide), congrArg (fun x => x.2.2.2) effect⟩
  | clearHigh =>
    have effect := clear_high s live
    exact ⟨[], extra_accesses (.dropHigh .rax) s, (fun x empty => False.elim (List.not_mem_nil empty)),
      regs_hold (s := s) (r := .rax) (congrArg Prod.fst effect) (by decide), congrArg (fun x => x.2.2.2) effect⟩
  | clampBottom =>
    have effect := clamp_low s live
    exact ⟨[], observed_site rfl, (fun x empty => False.elim (List.not_mem_nil empty)),
      regs_hold (s := s) (r := .rax) (congrArg Prod.fst effect) (by decide), congrArg (fun x => x.2.2.2) effect⟩
  | dest | clearWord | clearPrevious | counter =>
    refine ⟨[], observed_site rfl, (fun x empty => False.elim (List.not_mem_nil empty)), ?_, ?_⟩
    all_goals
      simp (config := {decide := true}) [InputAddresses, saveDestination, step, Cpu.stopped, live,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
        Cpu.undefBit, Value.trunc, Value.writeView, Regs.get_set_ne]

set_option maxRecDepth 8192 in
private theorem setup_members {i : Instr} (h : i ∈ inputCode) : SetupOp i := by
  simp only [inputCode, loadScalar, loadCoordinate, initializePoints,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' rcases h with rfl | h
  all_goals first
    | exact .dest | exact .clampBottom | exact .clampTop | exact .clearHigh
    | exact .clearWord | exact .clearPrevious | exact .counter
    | exact .readScalar _ (by decide) _ | exact .readCoordinate _ (by decide) _
    | exact .storeWord _ (by decide) _ | exact .storeOne _ (by decide) _

private theorem SetupOp.linear {i : Instr} (form : SetupOp i) : LinearForm i := by
  cases form <;> first
    | exact .extra .clamp | exact .extra (.dropHigh .rax)
    | exact .standard (operation_checked rfl) rfl

private theorem inputCode_matches : checkSetup 17 inputCode = true := by decide +kernel

private theorem invocation_grants {base : Val} (c : Invocation base) (s : Cpu)
    (ready : InputAddresses (enter c.cpu) s) (event : DataAccess) (access : footprints s event) :
    ∀ p, DataByte event p → canonical p = true ∧
      (if event.write then c.authority.writable p else c.authority.readable p) := by
  have entered : (enter c.cpu).regs = c.cpu.regs.set .rsp (c.cpu.regs.get .rsp - 568#64) :=
    (entry_frame _ c.live).1
  rcases access with ⟨i, bounded, rfl⟩ | ⟨i, bounded, rfl⟩ | ⟨i, bounded, rfl⟩
  · rintro _ ⟨j, fit, rfl⟩
    change j < 8 at fit
    change canonical ((s.regs.get .rsp + BitVec.ofNat 64 i) + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((s.regs.get .rsp + BitVec.ofNat 64 i) + BitVec.ofNat 64 j)
    rw [ready.1, c.localBase, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have p := caller_region_contains_offset _ c.allocationValid (208 + (i + j)) (by change _ < 776; omega)
    have allowed := c.stackRights _ p
    exact ⟨allowed.1, allowed.2.2⟩
  · rintro _ ⟨j, fit, rfl⟩
    change j < 8 at fit
    change canonical ((s.regs.get .rdi + BitVec.ofNat 64 i) + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((s.regs.get .rdi + BitVec.ofNat 64 i) + BitVec.ofNat 64 j)
    rw [ready.2.1, entered, Regs.get_set_ne _ _ _ _ (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.scalarRead _ (caller_region_contains_offset _ c.scalarValid _ (by change i + j < 32; omega))
  · rintro _ ⟨j, fit, rfl⟩
    change j < 8 at fit
    change canonical ((s.regs.get .rsi + BitVec.ofNat 64 i) + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((s.regs.get .rsi + BitVec.ofNat 64 i) + BitVec.ofNat 64 j)
    rw [ready.2.2, entered, Regs.get_set_ne _ _ _ _ (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.coordinateRead _ (caller_region_contains_offset _ c.coordinateValid _ (by change i + j < 32; omega))

private theorem input_operands {base : Val} (c : Invocation base) {s : Cpu} (ops : List Instr)
    (known : ∀ i ∈ ops, SetupOp i) (ready : InputAddresses (enter c.cpu) s) (live : s.ms = none) :
    OperandGrants c.authority ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨data, seen, layout, persisted, awake⟩ := (known i List.mem_cons_self).effect s live
    exact ⟨⟨data, seen, fun e hit => invocation_grants c s ready e (layout e hit)⟩,
      ih (fun j h => known j (List.mem_cons_of_mem i h)) (ready.trans persisted) awake⟩

theorem Invocation.inputPath {base : Val} (c : Invocation base)
    (code : Crypto.Poly1305.X86_64.loaded instructions base (enter c.cpu)) :
    NativeReplay base (scopeOf base c.cpu) c.authority (enter c.cpu)
      (straightEvents inputCode (enter c.cpu)) (afterInput (enter c.cpu)) := by
  have awake : (enter c.cpu).ms = none := (entry_frame _ c.live).2.2.2
  have atInput : (enter c.cpu).rip = base + BitVec.ofNat 64 17 := by
    have h : (enter c.cpu).rip = c.cpu.rip + 17#64 := (entry_frame _ c.live).2.2.1
    rw [h, c.entry]
  have grants := input_operands c inputCode (fun _ h => setup_members h) ⟨rfl, rfl, rfl⟩ awake
  have ending : execute inputCode (enter c.cpu) = afterInput (enter c.cpu) := by
    simp only [inputCode, Crypto.Poly1305.X86_64.execute_append]
    rfl
  rw [← ending]
  exact run_linear atInput (by decide +kernel) inputCode_matches code c.images.topRights c.imageScope.main
    (fun _ h => (setup_members h).linear) grants (ending.symm ▸ c.inputEntry.live)

private theorem SetupOp.public_access {i : Instr} (kind : SetupOp i) {s t : Cpu} (same : InputAddresses s t) :
    siteAccesses s i = siteAccesses t i := by
  cases kind with
  | readScalar off fit width =>
    rw [observed_site (load_word_accesses s _ _ _ _), observed_site (load_word_accesses t _ _ _ _), same.2.1]
  | readCoordinate off fit width =>
    rw [observed_site (load_word_accesses s _ _ _ _), observed_site (load_word_accesses t _ _ _ _), same.2.2]
  | storeWord off fit width =>
    rw [observed_site (save_word_accesses s _ _ _ _), observed_site (save_word_accesses t _ _ _ _), same.1]
  | storeOne off fit width =>
    have known (u : Cpu) : localAccesses u (initOne (BitVec.ofNat 64 off) width) =
        some [writeWord (u.regs.get .rsp + BitVec.ofNat 64 off)] := by
      simp [initOne, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
        Ea.addr, Ea.offset, writeWord]
    rw [observed_site (known s), observed_site (known t), same.1]
  | dest | clampBottom | clampTop | clearHigh | clearWord | clearPrevious | counter => rfl

private theorem input_public_aux (ops : List Instr) {s t : Cpu}
    (shape : ∀ i ∈ ops, SetupOp i) (pc : s.rip = t.rip)
    (already : InputAddresses s t) (liveS : s.ms = none) (liveT : t.ms = none) :
    straightEvents ops s = straightEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    have kind := shape i List.mem_cons_self
    obtain ⟨dataS, hS, _, regsS, awakeS⟩ := kind.effect s liveS
    obtain ⟨dataT, hT, _, regsT, awakeT⟩ := kind.effect t liveT
    have remain : InputAddresses (step i s) (step i t) := ⟨
      regsT.1.trans (already.1.trans regsS.1.symm),
      regsT.2.1.trans (already.2.1.trans regsS.2.1.symm),
      regsT.2.2.trans (already.2.2.trans regsS.2.2.symm)⟩
    have cursor : (step i s).rip = (step i t).rip := by
      rw [kind.linear.next_pc s liveS awakeS, kind.linear.next_pc t liveT awakeT, pc]
    have more := ih (fun j h => shape j (List.mem_cons_of_mem _ h)) cursor remain awakeS awakeT
    simp only [straightEvents, kind.public_access already, pc, more]

theorem input_events_agree {s t : Cpu} (pc : s.rip = t.rip) (addresses : InputAddresses s t)
    (left : s.ms = none) (right : t.ms = none) :
    straightEvents inputCode s = straightEvents inputCode t :=
  input_public_aux inputCode (fun _ => setup_members) pc addresses left right


end Crypto.X25519.Ladder.X86_64
