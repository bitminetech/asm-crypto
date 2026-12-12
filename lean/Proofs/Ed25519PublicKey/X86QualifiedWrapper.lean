import Proofs.Ed25519PublicKey.X86SharedCallerTrace
import Proofs.Ed25519PublicKey.X86QualifiedMemory
import Proofs.Ed25519PublicKey.X86FragmentFromText
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Environment Event ReportedAccess)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority step_mov)
open Crypto.SHA512Block.X86_64 (MachineSeedPath MachineSeedReplay SeedCallPlacement seedCall seedCallAccess)
open Crypto.Keccak256 (byteLength)

structure WrapperText (base : Val) (s : Cpu) (auth : Authority) : Prop where
  valid : (wrapperRegion base).Valid
  loaded : loaded entryImage base s
  exec : ∀ p, (wrapperRegion base).Contains p → auth.executable p

def wrapperAuthority (profile : LinkProfile) (base : Val) (root : Cpu) (auth : Authority) : Authority where
  readable p := (scope profile base root).protected p ∧ auth.readable p
  writable p := (scope profile base root).exclusive p ∧ auth.writable p
  executable p := (wrapperRegion base).Contains p ∧ auth.executable p

theorem wrapperRights {profile base root auth} :
    ScopedAuthority (scope profile base root) (wrapperAuthority profile base root auth) :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => .inl (.inl h.1)⟩

theorem wrapperCode {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) :
    CodeAuthority entryImage base (wrapperAuthority profile base root auth) := by
  refine ⟨?_, fun p e w => layout.separate p (.inl e.1) w.1⟩
  intro i fit
  have held := caller_region_contains_offset (wrapperRegion base) text.valid i fit
  exact ⟨layout.canonical _ (.inl (.inl held)), held, text.exec _ held⟩

private theorem stackByte {profile base root auth} (layout : Layout profile base root auth) {depth j : Nat}
    (fits : depth ≤ 1416) (within : j < depth) :
    (rootFrame root).Contains (root.regs.get .rsp - BitVec.ofNat 64 depth + BitVec.ofNat 64 j) := by
  have off : 1416 - depth + j < 1416 := by omega
  have adjust : root.regs.get .rsp - BitVec.ofNat 64 depth + BitVec.ofNat 64 j =
      (rootFrame root).base + BitVec.ofNat 64 (1416 - depth + j) := by
    unfold rootFrame Crypto.HMACSHA256.stackRegion
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have sum : (1416#64 : Val) = BitVec.ofNat 64 depth + BitVec.ofNat 64 (1416 - depth) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
    rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [adjust]
  exact caller_region_contains_offset (rootFrame root) (stackRegion_valid _ _ layout.stackSpace) _ off

theorem observation_eq_scalar (code : List Instr) (s : Cpu) :
    Crypto.SHA512Block.X86_64.blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

private theorem replayLength {auth base s out code events}
    (path : MachineSeedReplay decode entryImage base auth s code events out) :
    events.length = code.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem saveReplay {profile base root auth} (layout : Layout profile base root auth)
    (text : WrapperText base root auth) (entry : root.rip = base) (live : root.ms = none) :
    ∃ events, CallerReplay base (wrapperAuthority profile base root auth) root events (savedCaller root) ∧ events.length = 7 ∧ events = observeScalarCode save root := by
  let localAuth := wrapperAuthority profile base root auth
  have slots (i : Nat) (fit : i < 6) (p : Val)
      (byte : DataByte ⟨true, root.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p) :
      canonical p = true ∧ localAuth.writable p := by
    obtain ⟨j, hj, rfl⟩ := byte
    have lt : j < 8 := hj
    have held := stackByte layout (depth := 8 * (i + 1)) (j := j) (by omega) (by omega)
    exact ⟨layout.canonical _ (.inr (.inl held)), .inl held, layout.writeStack _ held⟩
  have data := callerEnter_granted 200#64 7 live slots
  have checked : checkedFragment decode entryImage 0 save = true := by decide +kernel
  have pc : root.rip = base + BitVec.ofNat 64 0 := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have placement := fragmentPlacement_fromText checked pc text.loaded (wrapperCode layout text)
    data (saved_caller_effect root live).1
  have ran := Crypto.SHA512Block.X86_64.seedReplay_observed placement
  rw [observation_eq_scalar] at ran
  exact ⟨_, CallerReplay.scalar ran, (replayLength ran).trans (by decide +kernel), rfl⟩

theorem callPlacement {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) {off : Nat} {disp : Val} (fit : off + 5 ≤ 89)
    (site : current.rip = base + BitVec.ofNat 64 off) (live : current.ms = none)
    (stack : current.regs.get .rsp = root.regs.get .rsp - 248#64)
    (target : canonical (current.rip + 5#64 + disp) = true) :
    SeedCallPlacement entryImage base (wrapperAuthority profile base root auth) current off disp := by
  refine ⟨site, text.loaded, live, ⟨?_, ?_⟩, target⟩
  · rintro p ⟨j, small, rfl⟩
    change j < 5 at small
    rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (wrapperCode layout text).code _ (by change off + j < 89; omega)
  · intro a present p byte
    rw [seedCallAccess, List.mem_singleton] at present
    subst a
    obtain ⟨j, small, rfl⟩ := byte
    change j < 8 at small
    change canonical (current.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    rw [stack, BitVec.sub_sub]
    have held := stackByte layout (depth := 256) (j := j) (by decide) (by omega)
    exact ⟨layout.canonical _ (.inr (.inl held)), .inl held, layout.writeStack _ held⟩

theorem Scheduled.widen {profile base source target sc} {env : Environment sc} {tick s events out}
    (ran : Scheduled profile base source env tick s events out)
    (read : ∀ p, source.readable p → target.readable p)
    (write : ∀ p, source.writable p → target.writable p)
    (exec : ∀ p, source.executable p → target.executable p) :
    Scheduled profile base target env tick s events out := by
  induction ran with
  | nil => exact .nil _ _
  | step fetched form allowed owned rest ih =>
    refine .step fetched form ⟨fun p h => ⟨(allowed.1 p h).1, exec _ (allowed.1 p h).2⟩, ?_⟩ owned ih
    intro a seen p hit
    have permitted := allowed.2 a seen p hit
    refine ⟨permitted.1, ?_⟩
    by_cases h : a.write = true
    · simpa only [if_pos h] using write _ (by simpa only [if_pos h] using permitted.2)
    · simpa only [if_neg h] using read _ (by simpa only [if_neg h] using permitted.2)

theorem CallerReplay.runInCaller {profile base root auth s events out}
    (path : CallerReplay base (wrapperAuthority profile base root auth) s events out)
    (text : WrapperText base s auth)
    (env : Environment (scope profile base root)) (tick : Nat) :
    ∃ final, Scheduled profile base auth env tick s events final ∧
      final.rip = out.rip ∧ final.regs = out.regs ∧ final.ms = out.ms ∧
      KeepsBorrowed (scope profile base root) out.mem.read final.mem.read := by
  have code (j : Nat) (bound : j < byteLength entryImage) :
      (scope profile base root).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset (wrapperRegion base) text.valid j bound))
  obtain ⟨memory, ran, kept⟩ := path.schedule (profile := profile) wrapperRights code env tick s.mem (KeepsBorrowed.refl _ _)
  have original : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [original] at ran
  exact ⟨_, ran.widen (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2), rfl, rfl, rfl, kept⟩

theorem Scheduled.owns {profile base auth sc} {env : Environment sc} {tick s events out}
    (ran : Scheduled profile base auth env tick s events out) :
    ∀ e ∈ events, CallAccess sc (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction ran with
  | nil => simp
  | step fetched form allowed owned rest ih =>
    intro e found
    obtain rfl | h := List.mem_cons.mp found
    · exact owned
    · exact ih e h

theorem Scheduled.keepsShared {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) {p : Val} (held : (scope profile base root).shared p) :
    out.mem.read p = s.mem.read p :=
  ran.keepsCells p (.inl held) (fun e h wrote => layout.separate p held ((ran.owns e h).2.1 p wrote))

theorem WrapperText.advance {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (text : WrapperText base s auth)
    (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) : WrapperText base out auth := by
  refine ⟨text.valid, ?_, text.exec⟩
  intro j h
  exact (congrArg UInt8.ofBitVec (ran.keepsShared layout (.inl
    (caller_region_contains_offset (wrapperRegion base) text.valid j h)))).trans (text.loaded j h)

theorem WrapperText.scalarReplay {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) {off : Nat} {code : List Instr}
    (atPC : current.rip = base + BitVec.ofNat 64 off)
    (checked : checkedFragment decode entryImage off code = true)
    (data : observedDataGrants (wrapperAuthority profile base root auth) code current)
    (alive : (Crypto.ChaCha20.X86_64.execute code current).ms = none) :
    ∃ events, CallerReplay base (wrapperAuthority profile base root auth) current events
      (Crypto.ChaCha20.X86_64.execute code current) ∧ events.length = code.length ∧ events = observeScalarCode code current := by
  have placement := fragmentPlacement_fromText checked atPC text.loaded (wrapperCode layout text) data alive
  have ran := Crypto.SHA512Block.X86_64.seedReplay_observed placement
  rw [observation_eq_scalar] at ran
  exact ⟨_, CallerReplay.scalar ran, replayLength ran, rfl⟩

theorem WrapperText.expandNop {profile base root current auth} (layout : Layout profile base root auth)
    (text : WrapperText base current auth) (pc : current.rip = base + 20#64) (live : current.ms = none) :
    CallerReplay base (wrapperAuthority profile base root auth) current [(current.rip, nop, [])]
      {current with rip := current.rip + 3#64} := by
  apply CallerReplay.expandNop pc text.loaded live
  refine ⟨?_, by simp⟩
  rintro p ⟨j, fit, rfl⟩
  change j < 3 at fit
  rw [pc, BitVec.add_assoc, ← show BitVec.ofNat 64 20 = 20#64 from rfl, ← BitVec.ofNat_add]
  exact (wrapperCode layout text).code _ (by change 20 + j < 89; omega)

open Crypto.ChaCha20.X86_64 (execute)

private theorem movSetupData (s : Cpu) (auth : Authority) :
    observedDataGrants auth (expandSetup.take 1) s := by
  refine ⟨⟨[], rfl, ?_⟩, trivial⟩
  simp

private theorem leaSetupData (s : Cpu) (auth : Authority) :
    observedDataGrants auth (expandSetup.drop 2) s := by
  refine ⟨⟨[], rfl, ?_⟩, trivial⟩
  simp

def expandSetupEvents (base : Val) : List Event :=
  [(base + 17#64, expandSetup[0]!, []), (base + 20#64, nop, []),
    (base + 23#64, expandSetup[2]!, [])]

theorem expandSetupReplay {profile base root saved auth} (layout : Layout profile base root auth)
    (text : WrapperText base saved auth) (site : saved.rip = base + 17#64) (live : saved.ms = none) :
    ∃ events, CallerReplay base (wrapperAuthority profile base root auth) saved events (execute expandSetup saved) ∧ events.length = 3 ∧ events = expandSetupEvents base := by
  let first := execute (expandSetup.take 1) saved
  have move : first = {saved with rip := saved.rip + 3#64, regs := saved.regs.set .rbx (saved.regs.get .rsi)} := by
    simp (config := {decide := true}) [first, execute, expandSetup, step_mov, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset]
  have firstLive : first.ms = none := by rw [move]; exact live
  have firstPC : first.rip = base + 20#64 := by
    rw [move]
    change saved.rip + 3#64 = _
    rw [site, BitVec.add_assoc]
    rfl
  have firstText : WrapperText base first auth := by
    have memory : first.mem = saved.mem := by rw [move]
    refine ⟨text.valid, ?_, text.exec⟩
    intro j h
    change UInt8.ofBitVec (first.mem.read (base + BitVec.ofNat 64 j)) = _
    rw [memory]
    exact text.loaded j h
  obtain ⟨head, prep, firstCount, firstTrace⟩ := text.scalarReplay layout (off := 17)
    site (by decide +kernel) (movSetupData saved _) firstLive
  let bridge : Cpu := {first with rip := first.rip + 3#64}
  have middle := firstText.expandNop layout firstPC firstLive
  have bridgePC : bridge.rip = base + 23#64 := by
    change first.rip + 3#64 = _
    rw [firstPC, BitVec.add_assoc]
    rfl
  have bridgeText : WrapperText base bridge auth := ⟨text.valid, firstText.loaded, text.exec⟩
  have lastLive : (execute (expandSetup.drop 2) bridge).ms = none := by
    change (step ⟨.lea .q .rsi {base := some .rsp}, 4⟩ bridge).ms = none
    have bridgeLive : bridge.ms = none := firstLive
    rw [step_lea .q .rsi _ bridgeLive rfl]
    exact bridgeLive
  obtain ⟨tail, finish, lastCount, lastTrace⟩ := bridgeText.scalarReplay layout (off := 23)
    bridgePC (by decide +kernel) (leaSetupData bridge _) lastLive
  have serial : execute (expandSetup.drop 2) bridge = execute expandSetup saved := by
    change step ⟨.lea .q .rsi {base := some .rsp}, 4⟩ bridge =
      step ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (step nop first)
    rw [wrapperNop_step _ firstLive]
  have ran := (prep.append middle).append finish
  rw [serial] at ran
  refine ⟨head ++ [(first.rip, nop, [])] ++ tail, ran, ?_, ?_⟩
  · rw [List.length_append, List.length_append, firstCount, lastCount]
    rfl
  · rw [firstTrace, lastTrace]
    simp only [expandSetup, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      observeScalarCode, site, firstPC, bridgePC]
    rfl

theorem CallerReplay.keepsCode {base profile root auth s events out}
    (path : CallerReplay base (wrapperAuthority profile base root auth) s events out)
    (layout : Layout profile base root auth) (text : WrapperText base s auth) :
    WrapperText base out auth := by
  induction path with
  | nil => exact text
  | @step s out instr data events fetched form allowed rest ih =>
    apply ih
    refine ⟨text.valid, ?_, text.exec⟩
    intro j bound
    let p := base + BitVec.ofNat 64 j
    have held : (wrapperRegion base).Contains p := caller_region_contains_offset _ text.valid j bound
    have keep : ¬Crypto.X86_64.ObservedByte data true p := by
      rintro ⟨a, seen, write, hit⟩
      have grant := (allowed.2 a seen p hit).2
      rw [write, if_pos rfl] at grant
      exact layout.separate p (.inl held) grant.1
    exact (congrArg UInt8.ofBitVec (form.frame p keep)).trans (text.loaded j bound)

def callEvent (pc sp disp : Val) : Event := (pc, seedCall disp, [⟨true, sp - 8#64, 8⟩])

def openEvents (base : Val) (root : Cpu) : List Event :=
  observeScalarCode save root ++ expandSetupEvents base ++
    [callEvent (base + 27#64) (root.regs.get .rsp - 248#64) (1040#64 - 32#64)]

set_option maxRecDepth 16000 in
theorem openReplay {profile base root auth}
    (layout : Layout profile base root auth) (text : WrapperText base root auth)
    (entry : root.rip = base) (live : root.ms = none)
    (target : canonical (expandBase base) = true) :
    ∃ events out, CallerReplay base (wrapperAuthority profile base root auth) root events out ∧
      ExpandABI base root out ∧ out.regs.get .rbx = root.regs.get .rsi ∧ events.length = 11 ∧ events = openEvents base root ∧
      (∀ p, 8 ≤ (p - (root.regs.get .rsp - 256#64)).toNat →
        out.mem.read p = (savedCaller root).mem.read p) := by
  obtain ⟨a, head, firstCount, firstTrace⟩ := saveReplay layout text entry live
  have saved := saved_caller_effect root live
  have savedCode := head.keepsCode layout text
  have atSave : (savedCaller root).rip = base + 17#64 :=
    saved.2.1.trans (congrArg (· + 17#64) entry)
  obtain ⟨b, middle, secondCount, secondTrace⟩ := expandSetupReplay layout savedCode atSave saved.1
  let before := execute expandSetup (savedCaller root)
  have code := middle.keepsCode layout savedCode
  have stack : before.regs.get .rsp = root.regs.get .rsp - 248#64 := by
    have sp := (expandArguments (savedCaller root) saved.1).2.2.2.1
    rw [saved.2.2.1, Regs.get_set_same] at sp
    exact sp
  have control : before.rip = base + 27#64 ∧ before.ms = none := by
    change (execute expandSetup (savedCaller root)).rip = _ ∧ (execute expandSetup (savedCaller root)).ms = _
    simp (config := {decide := true}) [execute, expandSetup, step_mov, step_lea, saved.1, wrapperNop_step, saved.2.1,
      entry, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, BitVec.add_assoc]
  have canonicalTarget : canonical (before.rip + 5#64 + (1040#64 - 32#64)) = true := by
    have address : before.rip + 5#64 + (1040#64 - 32#64) = expandBase base := by
      rw [control.1]
      unfold expandBase
      bv_omega
    rw [address]
    exact target
  have place := callPlacement layout code (off := 27) (disp := 1040#64 - 32#64)
    (by decide) control.1 control.2 stack canonicalTarget
  have call := CallerReplay.call place (by decide) entry_decodes.2.2.1
  have binding := expand_call_bindings live place
  refine ⟨_, _, (head.append middle).append call,
    ⟨binding.1, binding.2.1, binding.2.2.1, binding.2.2.2.1, binding.2.2.2.2.1, binding.2.2.2.2.2.2⟩,
    binding.2.2.2.2.2.1, by rw [List.length_append, List.length_append, firstCount, secondCount]; rfl, ?_, ?_⟩
  · rw [firstTrace, secondTrace]
    change _ ++ _ ++ [(before.rip, seedCall _, seedCallAccess before)] = openEvents base root
    simp only [openEvents, callEvent, seedCallAccess, control.1, stack]
  intro p away
  have stepped := Crypto.HMACSHA256.X86_64.direct_call before (1040#64 - 32#64) control.2 canonicalTarget
  change step (seedCall (1040#64 - 32#64)) before = _ at stepped
  rw [stepped]
  change (before.mem.writeSize .q (before.regs.get .rsp - 8#64) (before.rip + 5#64)).read p = _
  rw [stack, BitVec.sub_sub, show (248#64 : Val) + 8#64 = 256#64 from rfl,
    (expandArguments (savedCaller root) saved.1).2.2.2.2]
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ away

end Crypto.Ed25519.PublicKey.X86_64.Qualified
