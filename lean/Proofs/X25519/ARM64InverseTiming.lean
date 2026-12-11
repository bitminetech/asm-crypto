import Proofs.X25519Invert.ARM64Scheduled
import Proofs.X25519Invert.ARM64PublicLoop
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.X25519.Invert.ARM64.LadderTiming

set_option maxRecDepth 8192

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public savedFrame needsFlags checkPublicFragment)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode restoreCode enteredState
  enter_code save_code_events restore_code_events savedRegister writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals releaseLocals fragment_replay)
open Crypto.ChaCha20 (atByte)

structure EntryView (base : BitVec 64) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  caller : (image base).CodeLoaded cpu.mem
  callee : (Routine.multiply.image base).CodeLoaded cpu.mem
  exponentTable : (exponentImage base).CodeLoaded cpu.mem
  regions : EntryRegions cpu

private theorem save_public {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (a : SaveAccess s) (b : SaveAccess t) : decodedEvents (callerEnter 64) s = decodedEvents (callerEnter 64) t := by
  let enteredS := enteredState s 96#64
  let enteredT := enteredState t 96#64
  have top : enteredS.sp = enteredT.sp := congrArg (· - 96#64) sp
  have loc : enteredS.pc = enteredT.pc := congrArg (· + 28#64) pc
  have reserve := sp_immediate_observation_eq .SUB 64 false enteredS enteredT loc top
  have frame : Crypto.HMACSHA256.ARM64.frameEnterEvents s.pc s.sp 96#64 =
      Crypto.HMACSHA256.ARM64.frameEnterEvents t.pc t.sp 96#64 := by rw [pc, sp]
  have saveS : decodedEvents (saveCode 96#64) s = Crypto.HMACSHA256.ARM64.frameEnterEvents s.pc s.sp 96#64 :=
    save_code_events s _ a.aligned a.frameAligned a.frameWritable
  have saveT : decodedEvents (saveCode 96#64) t = Crypto.HMACSHA256.ARM64.frameEnterEvents t.pc t.sp 96#64 :=
    save_code_events t _ b.aligned b.frameAligned b.frameWritable
  have enteredA : runDecoded (saveCode 96#64) s = enteredS := enter_code s _ a.aligned a.frameAligned a.frameWritable
  have enteredB : runDecoded (saveCode 96#64) t = enteredT := enter_code t _ b.aligned b.frameAligned b.frameWritable
  simp only [callerEnter, decodedEvents_append, saveS, saveT, enteredA, enteredB, frame, decodedEvents]
  exact congrArg (fun event => Crypto.HMACSHA256.ARM64.frameEnterEvents t.pc t.sp 96#64 ++ [event]) reserve

private theorem entry_is_public {base : BitVec 64} (a b : EntryView base)
    (same : PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu) : decodedEvents entry a.cpu = decodedEvents entry b.cpu := by
  let s := a.cpu
  let t := b.cpu
  let x := reserved s
  let y := reserved t
  have savedS := initial_save s a.regions
  have savedT := initial_save t b.regions
  have initS := initial_initialize s a.regions
  have initT := initial_initialize t b.regions
  have pathS := entry_trace s a.pc a.caller a.live savedS initS
  have pathT := entry_trace t b.pc b.caller b.live savedT initT
  obtain ⟨_, xSP, xDst, xSrc, _, xPC⟩ := reserved_effect s savedS
  obtain ⟨_, ySP, yDst, ySrc, _, yPC⟩ := reserved_effect t savedT
  have xOffset : x.pc = base + 32#64 := xPC.trans (congrArg (· + 32#64) a.pc)
  have yOffset : y.pc = base + 32#64 := yPC.trans (congrArg (· + 32#64) b.pc)
  have stack : x.sp = y.sp := xSP.trans ((congrArg (fun sp : BitVec 64 => sp - 96#64 - 64#64) same.stack).trans ySP.symm)
  have sameArgs : PublicRegisters [0#5, 1#5] x y := ⟨xOffset.trans yOffset.symm, stack, by
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact xDst.trans ((same.values 0#5 (by decide)).trans yDst.symm)
    · exact xSrc.trans ((same.values 1#5 (by decide)).trans ySrc.symm)⟩
  have checked : Crypto.Poly1305.ARM64.checkStraightLine image 32 initializeBody = true := by decide +kernel
  have first : Crypto.Poly1305.ARM64.checkStraightLine image 0 (callerEnter 64) = true := by decide +kernel
  obtain ⟨_, preS⟩ := fragment_replay first (by simpa using a.pc) a.caller ((reserved_effect s savedS).2.2.2.2.1.trans a.live)
  obtain ⟨_, preT⟩ := fragment_replay first (by simpa using b.pc) b.caller ((reserved_effect t savedT).2.2.2.2.1.trans b.live)
  have setupS := LinkedReplay.ofLocal (routine := .invert) preS (Crypto.Poly1305.ARM64.checkStraightLine_permitted first)
  have setupT := LinkedReplay.ofLocal (routine := .invert) preT (Crypto.Poly1305.ARM64.checkStraightLine_permitted first)
  have doneS : (runDecoded initializeBody x).status = .Running := by
    have same : runDecoded entry s = runDecoded initializeBody x := by rw [split_entry, Crypto.Poly1305.ARM64.run_append]; rfl
    exact congrArg Arm64.State.status same.symm |>.trans pathS.final_running
  have doneT : (runDecoded initializeBody y).status = .Running := by
    have same : runDecoded entry t = runDecoded initializeBody y := by rw [split_entry, Crypto.Poly1305.ARM64.run_append]; rfl
    exact congrArg Arm64.State.status same.symm |>.trans pathT.final_running
  obtain ⟨_, restS⟩ := fragment_replay checked xOffset (setupS.keeps_code a.caller) doneS
  obtain ⟨_, restT⟩ := fragment_replay checked yOffset (setupT.keeps_code b.caller) doneT
  have checkedPublic : checkPublicFragment [0#5, 1#5] initializeBody = true := by decide +kernel
  have independent : needsFlags initializeBody = false := by decide +kernel
  have tail := (replay_public restS restT sameArgs
    (fun impossible => False.elim (Bool.false_ne_true (independent.symm.trans impossible))) checkedPublic).1
  have rest : decodedEvents initializeBody x = decodedEvents initializeBody y := by
    exact restS.decoded_events.symm.trans (tail.trans restT.decoded_events)
  rw [split_entry, decodedEvents_append, decodedEvents_append, save_public same.pc same.stack savedS savedT]
  exact congrArg₂ List.append rfl rest

private theorem return_events (initial current : Arm64.State) (frame : SavedFrame initial current)
    (access : FinishAccess current) :
    let ready := runDecoded finishBody current
    let released := releaseLocals ready 64
    decodedEvents (callerLeave 64) ready =
      instructionObservation (Crypto.Poly1305.ARM64.addImm .sp .sp 64) ready ::
        Crypto.HMACSHA256.ARM64.frameReturnEvents released.pc (savedFrame initial) 96#64 (initial.readReg64 .lr) := by
  let ready := runDecoded finishBody current
  let released := releaseLocals ready 64
  obtain ⟨mem, stack, _, _⟩ := finish_body current access
  have top : released.sp = savedFrame initial := by
    change ready.sp + 64#64 = _
    rw [show ready.sp = current.sp from stack, frame.stack, BitVec.sub_add_cancel]
  have aligned : released.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [top, frame.aligned]
    rfl
  have canRead (i : Fin 12) : released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [top]
    change ready.mem.canRead _ 8 = true
    rw [mem, storeWords_eq]
    exact writeWords_canRead _ _ _ _ _ _ (frame.readable i)
  have link : released.mem.read64 (released.sp + 8#64) = initial.readReg64 .lr := by
    rw [top]
    change ready.mem.read64 (atByte (savedFrame initial) (8 * (1 : Fin 12).val)) = _
    rw [← show current.mem.read64 _ = initial.readReg64 .lr from frame.values 1]
    apply read64_eq_of_cells
    intro j
    rw [mem, storeWords_eq]
    exact writeWords_outside _ _ _ _ _ (frame.outsideOutput 1 j)
  change instructionObservation _ ready :: decodedEvents (restoreCode 96#64)
      (Crypto.ChaCha20.ARM64.execute _ ready) = _
  rw [Crypto.Poly1305.ARM64.release_locals, restore_code_events released _ aligned canRead, link, top]

private theorem finish_is_public {base : BitVec 64} {a b s t : Arm64.State}
    (pcS : s.pc = base + 0x88#64) (pcT : t.pc = base + 0x88#64)
    (sp : s.sp = t.sp) (destination : s.readReg64 .x19 = t.readReg64 .x19)
    (frameS : SavedFrame a s) (frameT : SavedFrame b t) (ret : a.readReg64 .lr = b.readReg64 .lr)
    (codeS : (image base).CodeLoaded s.mem) (codeT : (image base).CodeLoaded t.mem)
    (accessS : FinishAccess s) (accessT : FinishAccess t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (callerSP : a.sp = b.sp) : decodedEvents finish s = decodedEvents finish t := by
  let x := runDecoded finishBody s
  let y := runDecoded finishBody t
  obtain ⟨_, xSP, xLive, xPC⟩ := finish_body s accessS
  obtain ⟨_, ySP, yLive, yPC⟩ := finish_body t accessT
  have samePC : x.pc = y.pc := xPC.trans ((congrArg (· + 16#64) (pcS.trans pcT.symm)).trans yPC.symm)
  have sameSP : x.sp = y.sp := xSP.trans (sp.trans ySP.symm)
  have head : Crypto.Poly1305.ARM64.checkStraightLine image 136 finishBody = true := by decide +kernel
  obtain ⟨_, first⟩ := fragment_replay head pcS codeS (xLive.trans liveS)
  obtain ⟨_, second⟩ := fragment_replay head pcT codeT (yLive.trans liveT)
  have pub : PublicRegisters [19#5] s t := ⟨pcS.trans pcT.symm, sp, by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact destination⟩
  have preceding : decodedEvents finishBody s = decodedEvents finishBody t :=
    first.decoded_events.symm.trans ((replay_public first second pub (by intro impossible; contradiction) (by decide +kernel)).1.trans second.decoded_events)
  rw [split_finish, decodedEvents_append, decodedEvents_append, preceding, return_events a s frameS accessS,
    return_events b t frameT accessT]
  have final : savedFrame a = savedFrame b := congrArg (· - 96#64) callerSP
  have finalPC : (releaseLocals x 64).pc = (releaseLocals y 64).pc := congrArg (· + 4#64) samePC
  have release := sp_immediate_observation_eq .ADD 64 false x y samePC sameSP
  rw [final, finalPC, ret]
  exact congrArg (fun event => decodedEvents finishBody t ++ event ::
    Crypto.HMACSHA256.ARM64.frameReturnEvents (releaseLocals y 64).pc (savedFrame b) 96#64 (b.readReg64 .lr)) release

private structure PublicStages {base : BitVec 64} (c : EntryView base) : Prop where
  pc : (runDecoded entry c.cpu).pc = base + 0x38#64
  index : (runDecoded entry c.cpu).readReg64 .x20 = 254#64
  start : LinkedReplay base c.cpu (decodedEvents entry c.cpu) (runDecoded entry c.cpu)
  resources : LoopResources 254 (by decide) (runDecoded entry c.cpu)
  body : LinkedReplay base c.cpu (decodedEvents entry c.cpu ++ loopEvents 254 (by decide) (runDecoded entry c.cpu)) (bodyEnd c.cpu)
  finishPC : (bodyEnd c.cpu).pc = base + 0x88#64
  finishSP : (bodyEnd c.cpu).sp = savedFrame c.cpu - 64#64
  finishDst : (bodyEnd c.cpu).readReg64 .x19 = c.cpu.readReg64 .x1
  input : (runDecoded entry c.cpu).readReg64 .x21 = c.cpu.readReg64 .x0
  frame : SavedFrame c.cpu (bodyEnd c.cpu)
  access : FinishAccess (bodyEnd c.cpu)

private theorem EntryView.stages {base : BitVec 64} (c : EntryView base) : PublicStages c := by
  let head := runDecoded entry c.cpu
  let out := bodyEnd c.cpu
  have saved := initial_save c.cpu c.regions
  have init := initial_initialize c.cpu c.regions
  have start := entry_trace c.cpu c.pc c.caller c.live saved init
  obtain ⟨sp, _, dst, index, _, pc, src⟩ := entry_effect c.cpu saved init
  have headPC : head.pc = base + 0x38#64 := pc.trans (congrArg (· + 0x38#64) c.pc)
  have code := start.keeps_code c.caller
  have mul := start.keeps_code c.callee
  have table := start.keeps_code c.exponentTable
  have live := start.final_running
  have grant := entry_grants c.cpu c.regions
  have resources := loop_resources head 254 (by decide) headPC index code mul table live grant
  obtain ⟨loop, atFinish⟩ := loop_trace head 254 (by decide) headPC index code mul live resources
  have frame : BodyFrame head out := loop_frame head 254 (by decide) headPC index code mul live resources
  have kept := loop_keeps_grants head 254 (by decide) headPC index code mul live grant resources
  have body := start.append loop
  have output := frame.destination.trans dst
  exact ⟨headPC, index, start, resources, body, atFinish, frame.stack.trans sp, output, src,
    saved_frame c.cpu out c.regions frame, finish_access c.regions body kept output⟩

theorem boundary_events_public {base : BitVec 64} (a b : EntryView base)
    (same : PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu) : boundaryEvents a.cpu = boundaryEvents b.cpu := by
  have left := a.stages
  have right := b.stages
  have entrySP (c : EntryView base) : (runDecoded entry c.cpu).sp = savedFrame c.cpu - 64#64 :=
    (entry_effect c.cpu (initial_save c.cpu c.regions) (initial_initialize c.cpu c.regions)).1
  have stack := congrArg (fun p : BitVec 64 => p - 96#64 - 64#64) same.stack
  have head := entry_is_public a b same
  have rounds := loop_public 254 (by decide) left.pc right.pc
    ((entrySP a).trans (stack.trans (entrySP b).symm))
    (left.input.trans ((same.values 0#5 (by decide)).trans right.input.symm)) left.index right.index
    (left.start.keeps_code a.caller) (right.start.keeps_code b.caller)
    (left.start.keeps_code a.callee) (right.start.keeps_code b.callee) left.start.final_running right.start.final_running
    left.resources right.resources
  have finish := finish_is_public left.finishPC right.finishPC (left.finishSP.trans (stack.trans right.finishSP.symm))
    (left.finishDst.trans ((same.values 1#5 (by decide)).trans right.finishDst.symm)) left.frame right.frame
    (same.values 30#5 (by decide)) (left.body.keeps_code a.caller) (right.body.keeps_code b.caller)
    left.access right.access left.body.final_running right.body.final_running same.stack
  exact congrArg₂ List.append (congrArg₂ List.append head rounds) finish

end Crypto.X25519.Invert.ARM64.LadderTiming
