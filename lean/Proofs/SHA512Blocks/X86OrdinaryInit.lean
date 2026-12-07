import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.SHA512Blocks.X86OrdinaryEntry
import Proofs.SHA512Blocks.X86SeedWrapper

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority LeafGrants callerEnter caller_enter_execution entered_caller_state
  enteredCaller LeafImage linkPtr)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_granted observedDataGrants observedGrants_append checkedFragment
  fragmentPlacement_fromText fragment_keepsText)
open Crypto.SHA512CallerRebindImage.X86_64 (entry init)
open Crypto.Reference (ByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)


structure SeedWrapperInitMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  wrapperCode : CodeAuthority entry base auth
  wrapperBytes : loaded entry base s
  initCode : CodeAuthority init (base + 80#64) auth
  initBytes : loaded init (base + 80#64) s
  stack : ∀ j < 272, canonical ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 272#64) + BitVec.ofNat 64 j)
  iv : ∀ j < 64, canonical ((base + 2560#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((base + 2560#64) + BitVec.ofNat 64 j)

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
theorem initSite_memory (s : Cpu) (live : s.ms = none) :
    (initSite s).mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6 := by
  let saved := run (callerEnter 216#64 7) s
  have effect : saved = enteredCaller s 216#64 7 := caller_enter_execution s _ _ live
  have savedLive : saved.ms = none := by rw [effect, (entered_caller_state s 216#64 7).1]; exact live
  have keep (x : Cpu) (ok : x.ms = none) : (run wrapperInitArgs x).mem = x.mem := by
    simp (config := {decide := true}) [wrapperInitArgs, step, Cpu.stopped, ok, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have split : initSite s = run wrapperInitArgs saved := by
    rw [initSite, wrapperSetup_eq, run, List.foldl_append]
    rfl
  rw [split, keep saved savedLive, effect]
  exact (entered_caller_state s 216#64 7).2.2.2

structure WrapperInitSiteView (base : Val) (s : Cpu) : Prop where
  pc : (initSite s).rip = base + 26#64
  sp : (initSite s).regs.get .rsp = s.regs.get .rsp - 264#64
  state : (initSite s).regs.get .rdi = s.regs.get .rsp - 264#64
  live : (initSite s).ms = none
  descriptor : (initSite s).regs.get .rbx = s.regs.get .rdi
  output : (initSite s).regs.get .rbp = s.regs.get .rsi

set_option maxRecDepth 8192 in
theorem initSite_view {base auth s} (c : SeedWrapperInitMemory base auth s) : WrapperInitSiteView base s := by
  let saved := run (callerEnter 216#64 7) s
  have effect : saved = enteredCaller s 216#64 7 := caller_enter_execution s _ _ c.live
  have current := entered_caller_state s 216#64 7
  have live : saved.ms = none := by rw [effect, current.1]; exact c.live
  have sp : saved.regs.get .rsp = s.regs.get .rsp - 264#64 := by
    rw [effect, current.2.2.1, Regs.get_set_same, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]
    rfl
  have line : saved.rip = base + 17#64 := by rw [effect, current.2.1, c.pc]; rfl
  have final := wrapperInitArgs_effect saved live
  have split : initSite s = run wrapperInitArgs saved := by
    rw [initSite, wrapperSetup_eq, run, List.foldl_append]
    rfl
  have site : (initSite s).rip = base + 26#64 := by
    rw [split, final.1, line, BitVec.add_assoc]
    rfl
  have stack : (initSite s).regs.get .rsp = s.regs.get .rsp - 264#64 := by
    rw [split]; exact final.2.1.trans sp
  have target : (initSite s).regs.get .rdi = s.regs.get .rsp - 264#64 := by
    rw [split]; exact final.2.2.1.trans sp
  have ready : (initSite s).ms = none := by rw [split]; exact final.2.2.2.1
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
  exact fragmentPlacement_fromText (show checkedFragment seedDecode entry 0 wrapperSetup = true by decide +kernel)
    (by simpa using c.pc) c.wrapperBytes c.wrapperCode grants view.live

theorem initCallTarget {base s} (view : WrapperInitSiteView base s) :
    (initSite s).rip + 5#64 + 49#64 = base + 80#64 := by
  rw [view.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem wrapperInitCall_access {base auth s} (c : SeedWrapperInitMemory base auth s)
    (view : WrapperInitSiteView base s) (setup : WrapperAccess base auth s wrapperSetup) :
    SeedCallPlacement entry base auth (initSite s) 26 49#64 := by
  have landing : canonical ((initSite s).rip + 5#64 + 49#64) = true := by
    rw [initCallTarget view]
    simpa using (c.initCode.code 0 (by decide +kernel)).1
  have linked : loaded entry base (initSite s) := fragment_keepsText setup c.wrapperCode c.wrapperBytes
  refine ⟨view.pc, linked, view.live, ⟨?_, ?_⟩, landing⟩
  · rintro p ⟨j, hj, eq⟩
    change j < 5 at hj
    subst p
    change canonical ((initSite s).rip + BitVec.ofNat 64 j) = true ∧ auth.executable _
    rw [view.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapperCode.code _ (by
      have length : 31 ≤ Crypto.Keccak256.byteLength entry := by decide +kernel
      omega)
  · intro a hit p seen
    unfold seedCallAccess at hit
    rw [List.mem_singleton] at hit
    subst a
    obtain ⟨j, hj, eq⟩ := seen
    change j < 8 at hj
    subst p
    change canonical ((initSite s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
    rw [view.sp, BitVec.sub_sub, show 264#64 + 8#64 = 272#64 from rfl]
    exact c.stack _ (by omega)

theorem call_operands (s : Cpu) (disp : Val) (live : s.ms = none)
    (canon : canonical (s.rip + 5#64 + disp) = true) :
    let called := step (seedCall disp) s
    called.regs.get .rdi = s.regs.get .rdi ∧ called.regs.get .rsi = s.regs.get .rsi ∧
    called.regs.get .rdx = s.regs.get .rdx ∧ called.regs.get .rbx = s.regs.get .rbx ∧
    called.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ called.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  rw [show step (seedCall disp) s = _ from direct_call s disp live canon]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_same, Regs.get_set_ne]

structure SeedWrapperInitPlacement (base : Val) (auth : Authority) (s : Cpu) : Prop where
  setup : WrapperAccess base auth s wrapperSetup
  call : SeedCallPlacement entry base auth (initSite s) 26 49#64
  initLive : (initEntry s).ms = none
  initPC : (initEntry s).rip = base + 80#64
  initGrants : LeafGrants Crypto.SHA512.X86_64.leaf (base + 80#64) auth
    (Crypto.SHA512.X86_64.leafEntry (initEntry s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapperInit_placement {base auth s} (c : SeedWrapperInitMemory base auth s) :
    SeedWrapperInitPlacement base auth s := by
  have view := initSite_view c
  have setup := wrapperSetup_access c view
  have called := wrapperInitCall_access c view setup
  have result : initEntry s = _ := direct_call (initSite s) 49#64 view.live called.canonical
  have pc : (initEntry s).rip = base + 80#64 := by rw [result]; exact initCallTarget view
  have live : (initEntry s).ms = none := by rw [result]; exact view.live
  have args := call_operands (initSite s) 49#64 view.live called.canonical
  have dst : (initEntry s).regs.get .rdi = s.regs.get .rsp - 264#64 := args.1.trans view.state
  have sp : (initEntry s).regs.get .rsp = s.regs.get .rsp - 272#64 := by
    change (step (seedCall 49#64) (initSite s)).regs.get .rsp = _
    rw [args.2.2.2.2.1, view.sp, BitVec.sub_sub]
    rfl
  have leaf : Crypto.SHA512.X86_64.leafEntry (initEntry s) = _ :=
    Crypto.SHA512.X86_64.begin_effect _ live
  let middle := Crypto.SHA512.X86_64.leafEntry (initEntry s)
  let model := Crypto.SHA512.X86_64.leaf
  have source : model.source middle = base + 2560#64 := by
    rw [show middle = _ from leaf]
    change ((initEntry s).regs.set .rsi (Crypto.SHA512.X86_64.pool (initEntry s))).get .rsi = _
    rw [Regs.get_set_same, Crypto.SHA512.X86_64.pool, pc, BitVec.add_assoc]
    rfl
  have target : model.target middle = (s.regs.get .rsp - 272#64) + 8#64 := by
    rw [show middle = _ from leaf]
    change ((initEntry s).regs.set .rsi (Crypto.SHA512.X86_64.pool (initEntry s))).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), dst]
    exact ownFrame _ 264 (by decide)
  have stack : linkPtr middle = s.regs.get .rsp - 272#64 := by
    rw [show middle = _ from leaf]
    change ((initEntry s).regs.set .rsi (Crypto.SHA512.X86_64.pool (initEntry s))).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), sp]
  refine ⟨setup, called, live, pc, ⟨?_, ?_, ?_, ?_⟩⟩
  · have permits := c.initCode.code
    rw [wrapperFragments.1] at permits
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

theorem codeAuthority {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (image : List (Array UInt8)) (off : Nat)
    (fit : off + byteLength image ≤ 2624) :
    CodeAuthority image (base + BitVec.ofNat 64 off) (logicalAuthority base s m extent) := by
  refine ⟨?_, ?_⟩
  · intro j inside
    let p := base + BitVec.ofNat 64 off + BitVec.ofNat 64 j
    have atCode : (callMemory base s extent).image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.memory.imageValid _ (by change off + j < 2624; omega)
    exact ⟨call.canonical p (.inl (.inl (.inr atCode))), atCode⟩
  · intro p atCode writable
    rcases writable with digest | frame
    · exact call.memory.digestImage p ⟨digest, atCode⟩
    · exact call.memory.frameImage p ⟨frame, atCode⟩

private theorem placeInitFrame (s : Cpu) :
    s.regs.get .rsp - 272#64 = s.regs.get .rsp - 1032#64 + 760#64 := by
  rw [show 1032#64 = 272#64 + 760#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem callerInitMemory {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : SeedWrapperInitMemory base (logicalAuthority base s m extent) s := by
  let memory := callMemory base s extent
  have frame (j : Nat) (inFrame : j < 272) :
      memory.frame.Contains (s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j) := by
    rw [placeInitFrame, BitVec.add_assoc, ← show BitVec.ofNat 64 760 = 760#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.frameValid _ (by change 760 + j < 1032; omega)
  have table (j : Nat) (inTable : j < 64) :
      memory.image.Contains (base + 2560#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2560 = 2560#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.imageValid _ (by change 2560 + j < 2624; omega)
  refine ⟨call.entry, call.running, ?_, call.image.wrapper, ?_, call.image.initCode, ?_, ?_, ?_⟩
  · simpa using codeAuthority call entry 0 (by decide +kernel)
  · exact codeAuthority call init 80 (by decide +kernel)
  · intro j h
    exact ⟨call.canonical _ (.inr (.inr (frame j h))), .inr (frame j h)⟩
  · intro j h
    have inside := frame j (by omega)
    exact ⟨call.canonical _ (.inr (.inr inside)), .inl (.inr (.inr (.inl inside)))⟩
  · intro j h
    have inside := table j h
    exact ⟨call.canonical _ (.inl (.inl (.inr inside))), .inl (.inr (.inr (.inr inside)))⟩

theorem callerInitPlacement {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : SeedWrapperInitPlacement base (logicalAuthority base s m extent) s :=
  seedWrapperInit_placement (callerInitMemory call)

end Crypto.SHA512Blocks.X86_64.Caller
