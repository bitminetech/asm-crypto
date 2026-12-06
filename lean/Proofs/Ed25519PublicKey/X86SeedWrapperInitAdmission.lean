import Proofs.Ed25519PublicKey.X86CallerHashSeed

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority LeafGrants callerEnter caller_enter_execution entered_caller_state
  enteredCaller LeafImage linkPtr)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call)
open Crypto.X86_64.FieldReplay (loaded)

structure SeedWrapperInitMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  wrapperCode : CodeAuthority wrapperImage base auth
  wrapperBytes : loaded wrapperImage base s
  initCode : CodeAuthority wrapperInitImage (base + 80#64) auth
  initBytes : loaded wrapperInitImage (base + 80#64) s
  stack : ∀ j < 272, canonical ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j)
  iv : ∀ j < 64, canonical ((base + 0x990#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((base + 0x990#64) + BitVec.ofNat 64 j)

private def wrapperInitArgs : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]

private theorem wrapperSetup_eq : wrapperSetup = callerEnter 216#64 7 ++ wrapperInitArgs := rfl

private theorem wrapperInitArgs_effect (s : Cpu) (live : s.ms = none) :
    let out := run wrapperInitArgs s
    out.rip = s.rip + 9#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rsp ∧ out.ms = none ∧
      out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rsi := by
  simp (config := {decide := true}) [wrapperInitArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem wrapperInitSite_memory (s : Cpu) (live : s.ms = none) :
    (wrapperInitSite s).mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6 := by
  let saved := run (callerEnter 216#64 7) s
  have effect : saved = enteredCaller s 216#64 7 := caller_enter_execution s _ _ live
  have savedLive : saved.ms = none := by rw [effect, (entered_caller_state s 216#64 7).1]; exact live
  have keep (x : Cpu) (ok : x.ms = none) : (run wrapperInitArgs x).mem = x.mem := by
    simp (config := {decide := true}) [wrapperInitArgs, step, Cpu.stopped, ok, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have split : wrapperInitSite s = run wrapperInitArgs saved := by
    rw [wrapperInitSite, wrapperSetup_eq, run, List.foldl_append]
    rfl
  rw [split, keep saved savedLive, effect]
  exact (entered_caller_state s 216#64 7).2.2.2

structure WrapperInitSiteView (base : Val) (s : Cpu) : Prop where
  pc : (wrapperInitSite s).rip = base + 26#64
  sp : (wrapperInitSite s).regs.get .rsp = s.regs.get .rsp - 264#64
  state : (wrapperInitSite s).regs.get .rdi = s.regs.get .rsp - 264#64
  live : (wrapperInitSite s).ms = none
  descriptor : (wrapperInitSite s).regs.get .rbx = s.regs.get .rdi
  output : (wrapperInitSite s).regs.get .rbp = s.regs.get .rsi

set_option maxRecDepth 8192 in
theorem wrapperInitSite_view {base auth s} (c : SeedWrapperInitMemory base auth s) : WrapperInitSiteView base s := by
  let saved := run (callerEnter 216#64 7) s
  have effect : saved = enteredCaller s 216#64 7 := caller_enter_execution s _ _ c.live
  have current := entered_caller_state s 216#64 7
  have live : saved.ms = none := by rw [effect, current.1]; exact c.live
  have sp : saved.regs.get .rsp = s.regs.get .rsp - 264#64 := by
    rw [effect, current.2.2.1, Regs.get_set_same, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]
    rfl
  have line : saved.rip = base + 17#64 := by rw [effect, current.2.1, c.pc]; rfl
  have final := wrapperInitArgs_effect saved live
  have split : wrapperInitSite s = run wrapperInitArgs saved := by
    rw [wrapperInitSite, wrapperSetup_eq, run, List.foldl_append]
    rfl
  have site : (wrapperInitSite s).rip = base + 26#64 := by
    rw [split, final.1, line, BitVec.add_assoc]
    rfl
  have stack : (wrapperInitSite s).regs.get .rsp = s.regs.get .rsp - 264#64 := by
    rw [split]; exact final.2.1.trans sp
  have target : (wrapperInitSite s).regs.get .rdi = s.regs.get .rsp - 264#64 := by
    rw [split]; exact final.2.2.1.trans sp
  have ready : (wrapperInitSite s).ms = none := by rw [split]; exact final.2.2.2.1
  have savedPtr (r : GPR) (keep : r ≠ .rsp) : saved.regs.get r = s.regs.get r := by
    rw [effect, current.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm keep)
  refine ⟨site, stack, target, ready, ?_, ?_⟩
  · rw [split]
    exact final.2.2.2.2.1.trans (savedPtr .rdi (by decide))
  · rw [split]
    exact final.2.2.2.2.2.trans (savedPtr .rsi (by decide))

private theorem ownFrame (sp : Val) (n : Nat) (valid : n ≤ 272) :
    sp - BitVec.ofNat 64 n = (sp - 272#64) + BitVec.ofNat 64 (272 - n) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) valid]
  calc
    sp - BitVec.ofNat 64 n = sp + (-BitVec.ofNat 64 n) := BitVec.sub_eq_add_neg _ _
    _ = (sp - 272#64 + 272#64) + (-BitVec.ofNat 64 n) := by rw [BitVec.sub_add_cancel]
    _ = (sp - 272#64) + (272#64 - BitVec.ofNat 64 n) := by rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

set_option maxRecDepth 8192 in
private theorem wrapperSetup_access {base auth s} (c : SeedWrapperInitMemory base auth s)
    (view : WrapperInitSiteView base s) : WrapperAccess base auth s wrapperSetup := by
  have grants : observedDataGrants auth wrapperSetup s := by
    rw [wrapperSetup_eq, observedGrants_append]
    refine ⟨callerEnter_granted 216#64 7 c.live (fun i hi p ⟨j, hj, eq⟩ => ?_), ?_⟩
    · change j < 8 at hj
      subst p
      rw [ownFrame _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.stack _ (by omega)
    · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  exact fragmentPlacement_fromText (show checkedFragment seedDecode wrapperImage 0 wrapperSetup = true by decide +kernel)
    (by simpa using c.pc) c.wrapperBytes c.wrapperCode grants view.live

theorem initCallTarget {base s} (view : WrapperInitSiteView base s) :
    (wrapperInitSite s).rip + 5#64 + 49#64 = base + 80#64 := by
  rw [view.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem wrapperInitCall_access {base auth s} (c : SeedWrapperInitMemory base auth s)
    (view : WrapperInitSiteView base s) (setup : WrapperAccess base auth s wrapperSetup) :
    SeedCallPlacement wrapperImage base auth (wrapperInitSite s) 26 49#64 := by
  have landing : canonical ((wrapperInitSite s).rip + 5#64 + 49#64) = true := by
    rw [initCallTarget view]
    simpa using (c.initCode.code 0 (by decide +kernel)).1
  have linked : loaded wrapperImage base (wrapperInitSite s) := fragment_keepsText setup c.wrapperCode c.wrapperBytes
  refine ⟨view.pc, linked, view.live, ⟨?_, ?_⟩, landing⟩
  · rintro p ⟨j, hj, eq⟩
    change j < 5 at hj
    subst p
    change canonical ((wrapperInitSite s).rip + BitVec.ofNat 64 j) = true ∧ auth.executable _
    rw [view.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code _ (by
      have length : 31 ≤ Crypto.Keccak256.byteLength wrapperImage := by decide +kernel
      omega)
  · intro a hit p seen
    unfold seedCallAccess at hit
    rw [List.mem_singleton] at hit
    subst a
    obtain ⟨j, hj, eq⟩ := seen
    change j < 8 at hj
    subst p
    change canonical ((wrapperInitSite s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
    rw [view.sp, BitVec.sub_sub, show 264#64 + 8#64 = 272#64 from rfl]
    exact c.stack _ (by omega)

structure SeedWrapperInitPlacement (base : Val) (auth : Authority) (s : Cpu) : Prop where
  setup : WrapperAccess base auth s wrapperSetup
  call : SeedCallPlacement wrapperImage base auth (wrapperInitSite s) 26 49#64
  initLive : (wrapperInitEntry s).ms = none
  initPC : (wrapperInitEntry s).rip = base + 80#64
  initGrants : LeafGrants Crypto.SHA512.X86_64.leaf (base + 80#64) auth
    (Crypto.SHA512.X86_64.leafEntry (wrapperInitEntry s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapperInit_placement {base auth s} (c : SeedWrapperInitMemory base auth s) :
    SeedWrapperInitPlacement base auth s := by
  have view := wrapperInitSite_view c
  have setup := wrapperSetup_access c view
  have called := wrapperInitCall_access c view setup
  have result : wrapperInitEntry s = _ := direct_call (wrapperInitSite s) 49#64 view.live called.canonical
  have pc : (wrapperInitEntry s).rip = base + 80#64 := by rw [result]; exact initCallTarget view
  have live : (wrapperInitEntry s).ms = none := by rw [result]; exact view.live
  have args := call_operands (wrapperInitSite s) 49#64 view.live called.canonical
  have dst : (wrapperInitEntry s).regs.get .rdi = s.regs.get .rsp - 264#64 := args.1.trans view.state
  have sp : (wrapperInitEntry s).regs.get .rsp = s.regs.get .rsp - 272#64 := by
    change (step (seedCall 49#64) (wrapperInitSite s)).regs.get .rsp = _
    rw [args.2.2.2.2.1, view.sp, BitVec.sub_sub]
    rfl
  have leaf : Crypto.SHA512.X86_64.leafEntry (wrapperInitEntry s) = _ :=
    Crypto.SHA512.X86_64.begin_effect _ live
  let middle := Crypto.SHA512.X86_64.leafEntry (wrapperInitEntry s)
  let model := Crypto.SHA512.X86_64.leaf
  have source : model.source middle = base + 0x990#64 := by
    rw [show middle = _ from leaf]
    change ((wrapperInitEntry s).regs.set .rsi (Crypto.SHA512.X86_64.pool (wrapperInitEntry s))).get .rsi = _
    rw [Regs.get_set_same, Crypto.SHA512.X86_64.pool, pc, BitVec.add_assoc]
    rfl
  have target : model.target middle = (s.regs.get .rsp - 272#64) + 8#64 := by
    rw [show middle = _ from leaf]
    change ((wrapperInitEntry s).regs.set .rsi (Crypto.SHA512.X86_64.pool (wrapperInitEntry s))).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), dst]
    exact ownFrame _ 264 (by decide)
  have stack : linkPtr middle = s.regs.get .rsp - 272#64 := by
    rw [show middle = _ from leaf]
    change ((wrapperInitEntry s).regs.set .rsi (Crypto.SHA512.X86_64.pool (wrapperInitEntry s))).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), sp]
  refine ⟨setup, called, live, pc, ⟨?_, ?_, ?_, ?_⟩⟩
  · have permits := c.initCode.code
    rw [wrapperPaths_decode.1] at permits
    exact permits
  · intro j fit
    change canonical (model.source middle + BitVec.ofNat 64 j) = true ∧ auth.readable (model.source middle + BitVec.ofNat 64 j)
    rw [source]
    exact c.iv j fit
  · intro j fit
    change j < 72 at fit
    change canonical (model.target middle + BitVec.ofNat 64 j) = true ∧ auth.writable (model.target middle + BitVec.ofNat 64 j)
    rw [target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact c.stack (8 + j) (by omega)
  · intro j fit
    change canonical (linkPtr middle + BitVec.ofNat 64 j) = true ∧ auth.readable (linkPtr middle + BitVec.ofNat 64 j)
    rw [stack]
    exact c.link j fit

end Crypto.Ed25519.PublicKey.X86_64
